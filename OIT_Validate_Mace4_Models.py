#!/usr/bin/env python3
"""Independent finite evaluation of the pinned Anselm benchmark input fragment.
Not a general LADR parser and not a Lean certificate. Reject unsupported syntax.
Usage: python OIT_Validate_Mace4_Models.py artifact.zip [report.json]
"""
import hashlib, itertools, json, pathlib, re, sys, zipfile

TOKEN = re.compile(r'\s*(<->|->|!=|[A-Za-z_][A-Za-z_0-9]*|[()=,&|\-])')
PRECEDENCE = {'<->':1,'->':2,'|':3,'&':4}
class Parser:
    def __init__(self,s):
        self.ts=[]; pos=0
        while pos<len(s):
            if not s[pos:].strip(): break
            m=TOKEN.match(s,pos)
            if not m: raise ValueError('Unsupported formula syntax: '+s[pos:])
            self.ts.append(m[1]); pos=m.end()
        self.i=0
    def peek(self): return self.ts[self.i] if self.i<len(self.ts) else None
    def take(self,expected=None):
        t=self.peek()
        if t is None or (expected is not None and t!=expected): raise ValueError(('expected',expected,'got',t))
        self.i+=1; return t
    def name(self):
        t=self.take()
        if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*',t): raise ValueError('Not a name: '+t)
        return t
    def prefix(self):
        t=self.peek()
        if t=='(':
            self.take(); p=self.expr(); self.take(')'); return p
        if t=='-': self.take(); return ('not',self.prefix())
        if t in ('all','exists'):
            self.take(); v=self.name(); return (t,v,self.prefix())
        a=self.name()
        if self.peek()=='(':
            self.take(); args=[self.name()]
            while self.peek()==',': self.take(); args.append(self.name())
            self.take(')'); return ('rel',a,tuple(args))
        op=self.take()
        if op not in ('=','!='): raise ValueError('Unsupported atom: '+a+' '+op)
        return (op,a,self.name())
    def expr(self,minp=1):
        a=self.prefix()
        while PRECEDENCE.get(self.peek(),0)>=minp:
            op=self.take(); p=PRECEDENCE[op]
            a=(op,a,self.expr(p if op=='->' else p+1))
        return a
    def parse(self):
        a=self.expr()
        if self.peek() is not None: raise ValueError('Trailing tokens')
        return a

def parse_input(s):
    s=re.sub(r'%[^\n]*','',s)
    m=re.fullmatch(r'\s*formulas\(assumptions\)\s*\.(.*?)end_of_list\s*\.\s*',s,re.S)
    if not m: raise ValueError('Expected assumptions-only model query')
    return [Parser(x).parse() for x in m[1].split('.') if x.strip()]

ENTRY=re.compile(r'(function|relation)\(\s*(\w+)\s*(?:\(([_\s,]+)\))?\s*,\s*\[([\d,\s]+)\]\s*\)')
def parse_model(s):
    m=re.search(r'(?m)^\s*interpretation\(\s*(\d+)\s*,\s*\[[^\]]*\]\s*,\s*\[(.*?)\]\s*\)\s*\.',s,re.S)
    if not m: raise ValueError('Missing model')
    n=int(m[1]); fs={}; rs={}; pos=0
    if n<1: raise ValueError('Empty domain')
    for e in ENTRY.finditer(m[2]):
        if m[2][pos:e.start()].strip(' ,\r\n\t'): raise ValueError('Unsupported model table')
        pos=e.end(); kind,name,args,raw=e.groups(); arity=args.count('_') if args else 0
        vals=[int(x) for x in raw.split(',') if x.strip()]
        if len(vals)!=n**arity or any(v<0 or v>=(2 if kind=='relation' else n) for v in vals):
            raise ValueError('Invalid model table '+name)
        target=rs if kind=='relation' else fs
        if (name,arity) in target: raise ValueError('Duplicate table')
        target[name,arity]=vals
    if m[2][pos:].strip(' ,\r\n\t'): raise ValueError('Unsupported model tail')
    return n,fs,rs

def evaluate(f,model,env=None):
    n,fs,rs=model; env={} if env is None else env
    def term(t): return env[t] if t in env else fs[t,0][0]
    op,*a=f
    if op=='rel':
        name,args=a; idx=0
        for t in args: idx=idx*n+term(t)
        return bool(rs[name,len(args)][idx])
    if op in ('=','!='): return (term(a[0])==term(a[1])) == (op=='=')
    if op in ('all','exists'):
        v,p=a; vals=[evaluate(p,model,{**env,v:i}) for i in range(n)]
        return all(vals) if op=='all' else any(vals)
    vals=[evaluate(x,model,env) for x in a]
    if op=='not': return not vals[0]
    if op=='&': return all(vals)
    if op=='|': return any(vals)
    if op=='->': return not vals[0] or vals[1]
    if op=='<->': return vals[0]==vals[1]
    raise ValueError(op)

def sha(b): return hashlib.sha256(b).hexdigest()
def validate(path):
    records=[]
    with zipfile.ZipFile(path) as z:
        for p in sorted(z.namelist()):
            if not p.endswith('.out'): continue
            out=z.read(p); text=out.decode('utf-8')
            if not re.search(r'(?m)^\s*interpretation\s*\(',text): continue
            inp=z.read(p[:-4]+'.in'); formulas=parse_input(inp.decode('utf-8')); model=parse_model(text)
            vals=[evaluate(f,model) for f in formulas]
            if not all(vals): raise ValueError(f'{p}: false formulas {[i+1 for i,v in enumerate(vals) if not v]}')
            records.append(dict(name=p,domain=model[0],formulas=len(vals),allTrue=True,inputSHA256=sha(inp),outputSHA256=sha(out)))
    if not records: raise ValueError('No model witnesses inspected')
    return dict(protocol='Independent direct finite satisfaction evaluation; not proof replay or kernel certification',models=len(records),formulaEvaluations=sum(r['formulas'] for r in records),allTrue=True,records=records)

if __name__=='__main__':
    r=validate(sys.argv[1]); s=json.dumps(r,indent=2)+'\n'
    if len(sys.argv)>2: pathlib.Path(sys.argv[2]).write_text(s)
    print(s)
