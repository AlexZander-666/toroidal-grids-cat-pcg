"""Build and check the public declaration audit for the four local modules."""
import hashlib
import re
import sys
from pathlib import Path

modules = ('P51Order','P51Tree','P51Build','P51Main')
srcs = [(m,Path(m+'.lean').read_text()) for m in modules]
names = []
defs = []
for mod, text in srcs:
    if re.search(r'(?m)\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|set_option|opaque)\b',text):
        sys.exit('prohibited construct in '+mod)
    for kind,name in re.findall(r'(?m)^(theorem|def|structure) ([\w.]+)',text):
        names.append('Torus51.'+name)
        if kind!='theorem':
            defs.append('Torus51.'+name)
assert len(names)==len(set(names))==52
assert {'Torus51.'+s for s in ('original','classification','noCaterpillar','noDifference',
       'Model.recover','Labelling.build','cat_iff_difference','torusAdj',
       'leaf_iff_degree','Projection.formula','frameTree','sameSide')} <= set(names)
if len(sys.argv)==1:
    print('import P51Main')
    for name in defs:
        print('#print '+name)
    for name in names:
        print('#check @'+name)
        print('#print axioms '+name)
    print('#check @SimpleGraph.cycleGraph_adj\'')
    print('#check @SimpleGraph.cycleGraph_degree_three_le')
    print('#print SimpleGraph.boxProd')
    print('#print SimpleGraph.IsTree')
    print('#print SimpleGraph.dist')
else:
    raw=Path(sys.argv[1]).read_text()
    results={}
    for item in re.finditer(r"'(Torus51\.[\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw):
        key=item.group(1)
        assert key not in results,key
        results[key]={t.strip() for t in (item.group(2) or '').split(',') if t.strip()}
    if set(results)!=set(names):
        sys.exit('unexpected audit coverage '+str(set(results)^set(names)))
    allowed={'propext','Classical.choice','Quot.sound'}
    ax=set().union(*results.values())
    assert not ax-allowed,ax-allowed
    assert not re.search(r'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|error:|warning:',raw)
    print('Public declarations checked:',len(names))
    print('Transitive axioms:',sorted(ax))
    print('Audit SHA256:',hashlib.sha256(raw.encode()).hexdigest())
