# Third review cycle IV. Run after:
# node OIT_Reference_Benchmark.js --external > oit-external-input.json
# Rscript OIT_External_RoughSets.R oit-external-input.json oit-external-report.json
# Independent published comparator: CRAN RoughSets 1.3-8.
# https://doi.org/10.32614/CRAN.package.RoughSets
# https://search.r-project.org/CRAN/refmans/RoughSets/html/BC.LU.approximation.RST.html
suppressPackageStartupMessages(library(RoughSets))
suppressPackageStartupMessages(library(jsonlite))
args <- commandArgs(trailingOnly = TRUE)
stopifnot(length(args) == 2L, as.character(packageVersion("RoughSets")) == "1.3.8")
input <- fromJSON(args[1], simplifyVector = FALSE)
stopifnot(isTRUE(input$allChecksPassed), isTRUE(input$emptyAdmissionGuard))
compare <- function(config) {
  rows <- config$rows
  n <- length(rows)
  stopifnot(n > 0L)
  criterion <- vapply(rows, function(r) r$criterion, character(1))
  masks <- vapply(rows, function(r) as.integer(r$mask), integer(1))
  truth <- vapply(rows, function(r) r$truth, logical(1))
  active <- as.integer(config$activeMask)
  bits <- bitwShiftL(1L, seq_len(config$observations) - 1L)
  selected <- bits[bitwAnd(active, bits) != 0L]
  # With no active attributes a constant attribute encodes the universal block.
  # No criterion IDs, world IDs, or inactive observations enter the table.
  conditions <- if (length(selected) == 0L) {
    data.frame(universal = rep("same", n))
  } else {
    as.data.frame(setNames(lapply(selected, function(bit)
      ifelse(bitwAnd(masks, bit) == 0L, "absent", "present")),
      paste0("obs", selected)), stringsAsFactors = FALSE)
  }
  conditions$decision <- ifelse(truth, "yes", "no")
  dt <- SF.asDecisionTable(dataset = conditions,
    decision.attr = ncol(conditions), indx.nominal = seq_len(ncol(conditions)))
  ind <- BC.IND.relation.RST(dt, feature.set = seq_len(ncol(conditions)-1L))
  approx <- BC.LU.approximation.RST(dt, ind)
  lower <- approx$lower.approximation
  upper <- approx$upper.approximation
  stopifnot(setequal(names(lower), unique(conditions$decision)),
            setequal(names(upper), unique(conditions$decision)))
  ids <- seq_len(n)
  in_set <- function(x, name) ids %in% unlist(x[name], use.names = FALSE)
  lp <- in_set(lower, "yes")
  ln <- in_set(lower, "no")
  up <- in_set(upper, "yes")
  un <- in_set(upper, "no")
  stopifnot(all(lp == !un), all(ln == !up), all(up | un), !any(lp & ln))
  observed <- ifelse(lp, "positive", ifelse(ln, "negative", "open"))
  expected <- vapply(criterion, function(id) config$oit[[id]], character(1), USE.NAMES = FALSE)
  stopifnot(length(expected) == n, identical(unname(observed), unname(expected)))
  stopifnot(all(lp == (expected == "positive")),
            all(ln == (expected == "negative")),
            all(up == (expected != "negative")),
            all(un == (expected != "positive")))
  per_criterion <- lapply(unique(criterion), function(id) {
    v <- unique(observed[criterion == id])
    stopifnot(length(v) == 1L)
    list(criterion = id, oit = config$oit[[id]], roughsets = v)
  })
  list(case = config$case, activeMask = active, rows = n,
    localVerdictsCompared = length(per_criterion), verdicts = per_criterion,
    lowerPositive = which(lp), upperPositive = which(up),
    lowerNegative = which(ln), upperNegative = which(un),
    universalBlockAdapter = length(selected) == 0L)
}
results <- lapply(input$results, compare)
verdicts <- unlist(lapply(results, function(r) lapply(r$verdicts, function(v) v$roughsets)))
stopifnot(length(results) == 10L, sum(vapply(results, function(r) r$localVerdictsCompared, integer(1))) == 32L,
          setequal(verdicts, c("positive", "negative", "open")))
report <- list(protocol = "OIT third review cycle IV / independent published package comparison",
  package = "RoughSets", packageVersion = as.character(packageVersion("RoughSets")),
  rVersion = R.version.string, jsonliteVersion = as.character(packageVersion("jsonlite")),
  configurations = length(results),
  rowComparisons = sum(vapply(results, function(r) r$rows, integer(1))),
  localVerdictsCompared = sum(vapply(results, function(r) r$localVerdictsCompared, integer(1))),
  allChecksPassed = TRUE, results = results,
  limitations = c("Bounded proxies and synthetic control, not exhaustive FOL model classes.",
    "Empty admission is guarded by the JS benchmark; no empty table is sent to RoughSets.",
    "Zero active observations use a constant condition column.",
    "This checks agreement with an independent software implementation, not independent peer review, philosophical validity, novelty or superiority."))
write_json(report, args[2], pretty = TRUE, auto_unbox = TRUE)
cat("External comparison passed:", report$configurations, "configurations,",
    report$localVerdictsCompared, "criterion verdicts,", report$rowComparisons, "row comparisons\n")
