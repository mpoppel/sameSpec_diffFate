"""Tables for Section 6 and the appendix from the NB2 result files (results/nb2/*.csv) and the screen
(data/screening_results.csv). A run is at the optimum if its excess training loss is <= 1e-6 (lexc <= -6), the definition of the paper. Writes tables/tab_practice.tex, tab_real.tex, tab_screen.tex, tab_lr_data.tex, and, if the
robustness cells 2b and 2d of NB2 have been run, tab_lr_ext.tex and tab_budget.tex."""
from pathlib import Path
import numpy as np, pandas as pd

R, OUT = Path('results/nb2'), Path('tables'); OUT.mkdir(exist_ok=True)
E_, SH, SC = pd.read_csv(R / 'eval.csv'), pd.read_csv(R / 'shift_serial_minus_ancilla.csv'), pd.read_csv('data/screening_results.csv')
FLOOR, ARMS = -6, ['serial', 'ancilla', 'parallel2']                     # optimum: excess loss <= 1e-6
NAME = {'nottem': r'\texttt{nottem}', 'gasprice': r'\texttt{gasprice}', 'ibmclose': r'\texttt{ibmclose}', 'bump': 'Poisson kernel'}

def err_ratio(d):
    """held-out error (1 - R^2), serial over ancilla, paired by run index (same target; for real series the same data):
    median, 10% and 90% quantiles of the ratio, and the share of pairs in which serial is worse"""
    a = d[d.arm == 'ancilla'].set_index('run').test_R2; s = d[d.arm == 'serial'].set_index('run').test_R2
    r = ((1 - s) / (1 - a)).dropna()
    return r.median(), r.quantile(.1), r.quantile(.9), float((r > 1).mean())

# Table 2: synthetic targets
rows = [r'\begin{tabular}{llccccccc}\toprule',
        r' & & \multicolumn{3}{c}{runs at the optimum} & HL shift & \multicolumn{2}{c}{median test $R^2$} & held-out error \\',
        r'\cmidrule(lr){3-5}\cmidrule(lr){7-8}',
        r'target & $E$ & serial & ancilla & par.\,2 & serial$-$ancilla [95\%] & serial & ancilla & serial/ancilla \\\midrule']
for fam in ['flat', 'bump']:
    for E in sorted(E_[E_.family == fam].E.unique()):
        d = E_[(E_.family == fam) & (E_.E == E)]; c = {a: (d[d.arm == a].lexc <= FLOOR).mean() for a in ARMS}
        h = SH[(SH.family == fam) & (SH.E == E) & (SH['mode'] == 'adam')].iloc[0]
        r2 = {a: d[d.arm == a].test_R2.median() for a in ['serial', 'ancilla']}
        ratio = r'\textemdash' if fam == 'flat' else '{:.2f} [{:.2f}, {:.2f}]'.format(*err_ratio(d)[:3])
        rows.append(f'{fam} & {E} & {c["serial"]:.2f} & {c["ancilla"]:.2f} & {c["parallel2"]:.2f} & '
                    f'{h["shift"]:.1f} [{h.lo:.1f}, {h.hi:.1f}] & {r2["serial"]:.4f} & {r2["ancilla"]:.4f} & {ratio} \\\\')
    rows.append(r'\midrule' if fam == 'flat' else r'\bottomrule')
(OUT / 'tab_practice.tex').write_text('\n'.join(rows + [r'\end{tabular}']) + '\n')

# Table 3: real series
rows = [r'\begin{tabular}{lccccccc}\toprule',
        r' & & \multicolumn{2}{c}{runs at the optimum} & \multicolumn{2}{c}{median test $R^2$} & held-out error & serial runs \\',
        r'\cmidrule(lr){3-4}\cmidrule(lr){5-6}',
        r'series & $E$ & serial & ancilla & serial & ancilla & serial/ancilla [10\%, 90\%] & worse \\\midrule']
for fam in ['gasprice', 'ibmclose', 'nottem']:
    for E in [24, 32]:
        d = E_[(E_.family == fam) & (E_.E == E)]; c = {a: (d[d.arm == a].lexc <= FLOOR).mean() for a in ['serial', 'ancilla']}
        r2 = {a: d[d.arm == a].test_R2.median() for a in ['serial', 'ancilla']}; q = err_ratio(d)
        rows.append(f'{NAME[fam]} & {E} & {c["serial"]:.2f} & {c["ancilla"]:.2f} & {r2["serial"]:.4f} & '
                    f'{r2["ancilla"]:.4f} & {q[0]:.2f} [{q[1]:.2f}, {q[2]:.2f}] & {q[3]:.2f} \\\\')
(OUT / 'tab_real.tex').write_text('\n'.join(rows + [r'\bottomrule', r'\end{tabular}']) + '\n')

# Table: screen
s = SC[SC.status == 'screened'].sort_values('series')
rows = [r'\begin{tabular}{lrcccccc}\toprule',
        r'series (Rdatasets) & length & $R^2_{16}$ & $R^2_{24}$ & $R^2_{32}$ & $R^2_{32}-R^2_{16}$ & $\sup|f_{32}|$ & passes \\\midrule']
for _, r in s.iterrows():
    name = r.series.split(' (')[0].replace('_', r'\_')
    rows.append(f'\\texttt{{{name}}} & {int(r.n_total)} & ${r.R2_E16:.3f}$ & ${r.R2_E24:.3f}$ & ${r.R2_E32:.3f}$ & ${r.gain_16_32:+.3f}$ & '
                f'{r.sup_fit_E32:.2f} & {"yes" if r["pass"] else ""} \\\\')
(OUT / 'tab_screen.tex').write_text('\n'.join(rows + [r'\bottomrule', r'\end{tabular}']) + '\n')

# Table: selected learning rates (data)
lr = E_.drop_duplicates(['family', 'E', 'arm'])
rows = [r'\begin{tabular}{llccc}\toprule', r'target & $E$ & serial & ancilla & par.\,2 \\\midrule']
for fam in ['flat', 'bump', 'gasprice', 'ibmclose', 'nottem']:
    for E in sorted(lr[lr.family == fam].E.unique()):
        cell = lambda a: (lambda r: f'{r.lr:g}' + ('$^\\dagger$' if r.plateau_at_edge else ''))(lr[(lr.family == fam) & (lr.E == E) & (lr.arm == a)].iloc[0])
        rows.append(f'{NAME.get(fam, fam)} & {E} & {cell("serial")} & {cell("ancilla")} & {cell("parallel2")} \\\\')
(OUT / 'tab_lr_data.tex').write_text('\n'.join(rows + [r'\bottomrule', r'\end{tabular}']) + '\n')
# Robustness tables of NB2 (cells 2b and 2c); each is written only if its result files exist
fmt = lambda v, lo, hi: f'{v:+.1f} [{lo:+.1f}, {hi:+.1f}]'
if (R / 'ext_selection.csv').exists() and (R / 'shift_serial_minus_ancilla_ext.csv').exists():
    # Table: learning rates after bracketing the grid, and the serial − ancilla shift under tuned and bracketed rates
    SEL, SHX = pd.read_csv(R / 'ext_selection.csv'), pd.read_csv(R / 'shift_serial_minus_ancilla_ext.csv')
    def lr_cell(fam, E, a):
        s = SEL[(SEL.family == fam) & (SEL.E == E) & (SEL.arm == a)]
        if not len(s): return r'\textemdash'
        s = s.iloc[0]; txt = f'{s.lr_tuned:g}' if np.isclose(s.lr_tuned, s.lr_bracketed) else f'{s.lr_tuned:g}$\\to${s.lr_bracketed:g}'
        return txt + ('$^\\ast$' if s.saturated else ('$^\\dagger$' if s.still_at_edge else ''))
    rows = [r'\begin{tabular}{llccccc}\toprule',
            r' & & \multicolumn{3}{c}{learning rate (tuned $\to$ bracketed)} & \multicolumn{2}{c}{HL shift serial$-$ancilla [95\%]} \\',
            r'\cmidrule(lr){3-5}\cmidrule(lr){6-7}', r'target & $E$ & serial & ancilla & par.\,2 & tuned & bracketed \\\midrule']
    for fam in ['flat', 'bump', 'gasprice', 'ibmclose', 'nottem']:
        for E in sorted(SEL[SEL.family == fam].E.unique()):
            h = SHX[(SHX.family == fam) & (SHX.E == E)]
            sh = (fmt(h.iloc[0].shift_tuned, h.iloc[0].lo_tuned, h.iloc[0].hi_tuned), fmt(h.iloc[0]['shift'], h.iloc[0].lo, h.iloc[0].hi)) if len(h) else (r'\textemdash',) * 2
            rows.append(f'{NAME.get(fam, fam)} & {E} & ' + ' & '.join(lr_cell(fam, E, a) for a in ARMS) + f' & {sh[0]} & {sh[1]} \\\\')
    (OUT / 'tab_lr_ext.tex').write_text('\n'.join(rows + [r'\bottomrule', r'\end{tabular}']) + '\n')
if (R / 'budget_rates.csv').exists():
    # Table: step budget. Runs at the optimum (lexc <= FLOOR) out of n, serial | ancilla, per schedule; ancilla − serial
    # [Newcombe 95%] for the 4x held schedule
    BRt = pd.read_csv(R / 'budget_rates.csv'); BRt = BRt[BRt.thr == FLOOR]; scheds = ['1x', '4x held', '4x stretched']
    rows = [r'\begin{tabular}{llcccc}\toprule',
            r' & & \multicolumn{3}{c}{runs at the optimum, serial $|$ ancilla} & ancilla$-$serial [95\%] \\',
            r'\cmidrule(lr){3-5}',
            r'target & $E$ & 1$\times$ & 4$\times$ held & 4$\times$ stretched & 4$\times$ held \\\midrule']
    for (fam, E), b in BRt.groupby(['family', 'E'], sort=False):
        cells = []
        for sc in scheds:
            r = b[b.schedule == sc]
            cells.append(r'\textemdash' if not len(r) else f'{int(r.iloc[0].k_serial)}/{int(r.iloc[0].n_serial)} $|$ {int(r.iloc[0].k_ancilla)}/{int(r.iloc[0].n_ancilla)}')
        h = b[b.schedule == '4x held']
        cells.append(r'\textemdash' if not len(h) else f'{h.iloc[0]["diff"]:+.2f} [{h.iloc[0].lo:+.2f}, {h.iloc[0].hi:+.2f}]')
        rows.append(f'{NAME.get(fam, fam)} & {int(E)} & ' + ' & '.join(cells) + r' \\')
    (OUT / 'tab_budget.tex').write_text('\n'.join(rows + [r'\bottomrule', r'\end{tabular}']) + '\n')
print('written:', sorted(p.name for p in OUT.glob('*.tex')))
