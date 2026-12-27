"""Confirm that the Lean table is the signed digit encoding of the prices in the JSON file."""
import json
from pathlib import Path
from hashlib import sha256

def require(p):
    if not p:raise ValueError("Table binding did not match")
def encoded(a):
    return [(v,4624-b-17*c-289*d) for _,b,c,d,v in a]
def test(raw,s):
    require(sha256(raw).hexdigest()=="153268ec6dd4918c2ae382655b0cb8b3b025add51832c217e1f5ec4e8ec260fc")
    o=json.loads(raw)
    for i in range(2):
        name=f'price46set{i}'
        exp=f'def {name} : Kernel := ⟨[\n    '+',\n    '.join(
            f'({v},{j})' for v,j in encoded(o['rows'][i]))+'],\n    '+str(o['clique32'][i])+'⟩'
        require(s.count(exp)==1)
    require(s.count('def price46 : PairTest :=\n  ⟨'+str(o['cutoff'])+', ⟨price46set0, ')==1)
    require(str(o['scale']) in s and str(o['chord']) in s)
    require(s.count('theorem price46_base : budgets price46 104977 := by decide +kernel')==1)
def main():
    root=Path(__file__).resolve().parent
    raw=(root/'grid46.json').read_bytes()
    s=(root/'lean/ValuesSix.lean').read_text()
    test(raw,s)
    for what in [s.replace('4460','4461') if '4460' in s else s.replace('4623','4622'),s.replace('46, ⟨price46set','47, ⟨price46set'),s.replace('104977','104976')]:
        try:test(raw,what)
        except ValueError:continue
        raise ValueError('Accepted altered Lean binding')
    print("PASS signed table binding. REJECT three changed Lean inputs")
if __name__=='__main__':main()
