#!/usr/bin/env python3
"""Kontrollera att varje deklaration som citeras i STATEMENTS_new.md står ordagrant i Lean-källorna.

Strängare än check_statements.py: citatet måste också sluta där källans påstående slutar, dvs. följas av
` :=`, `:= by`, en tom rad, ett nytt kommandoord eller filslut. Ett tillägg i slutet av en sats (t.ex. `∨ True`)
upptäcks därför. Satserna i §3.1 måste finnas i ALLA femton fallfiler. Exit 1 vid avvikelse.
"""
import pathlib, re, sys
root = pathlib.Path(__file__).resolve().parent.parent
files = list((root / 'LeanResidy').glob('*.lean')) + list((root / 'LeanResidy' / 'X').glob('*.lean'))
src = {p: p.read_text() for p in files}
CASES = ['k17b', 'k17c', 'u38'] + [f'g17_{i}' for i in (0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13)]
md = (root / 'STATEMENTS_new.md').read_text()
# §3.1-blocket: alla femton fallfiler
sec31 = md.split('### 3.1')[1].split('### 3.2')[0]
blocks = [(b, None) for b in re.findall(r'```lean\n(.*?)```', md, re.S)]
need_all = set(re.findall(r'```lean\n(.*?)```', sec31, re.S))
END = re.compile(r'\s*(:=|\n\s*\n|\n(theorem|def|abbrev|structure|end|section|omit|private|variable|/-|--|include|namespace)\b|\n\s*/-|\n\s*--|\Z)')
def found_in(d, text):
    i = text.find(d)
    while i >= 0:
        if END.match(text, i + len(d)): return True
        i = text.find(d, i + 1)
    return False
bad = n = 0
for b, _ in blocks:
    for d in re.split(r'\n(?=(?:theorem|def|abbrev|structure) |  \(hD)', b.strip()):
        d = d.rstrip(); n += 1
        if b in need_all:
            miss = [c for c in CASES if not found_in(d, src[root / 'LeanResidy' / f'Case{c}.lean'])]
            if miss:
                bad += 1; print('SAKNAS i', miss, ':\n' + d + '\n')
        elif not any(found_in(d, t) for t in src.values()):
            bad += 1; print('INTE ORDAGRANT (eller förlängt i källan):\n' + d + '\n')
print(f'{n} deklarationer citerade, {n - bad} hittade ordagrant')
sys.exit(1 if bad else 0)
