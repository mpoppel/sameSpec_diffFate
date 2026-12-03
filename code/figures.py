"""Data figures of the paper from the result files alone (runs no circuit). Run from the supplement root:  python code/figures.py
Writes figures/fig_convergence_v2.pdf (Section 5: share of runs converged, loss <= 1e-6, from results/nb1/runs_*.csv) and
figures/fig_starts.pdf (Appendix, NB33 S1: share converged along gradient descent for five starts). fig_starts needs the loss curves
results/nb33/S1_*.npz from the archive; if they are absent, it uses results/nb33/S1_share_converged.csv, which this script writes
whenever the curves are present. The two schematic figures of the paper (no-flip tree, coupling) are TikZ drawings without data."""
from pathlib import Path
import numpy as np, pandas as pd, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt

EPS = 1e-6                                                     # one criterion in the whole paper
FIG = Path('figures'); FIG.mkdir(exist_ok=True)
plt.rcParams.update({'font.size': 8, 'font.family': 'serif', 'font.serif': ['STIXGeneral', 'Times New Roman', 'DejaVu Serif'],
                     'mathtext.fontset': 'stix', 'axes.titlesize': 8, 'axes.labelsize': 8, 'xtick.labelsize': 7, 'ytick.labelsize': 7,
                     'legend.fontsize': 7, 'pdf.fonttype': 42, 'ps.fonttype': 42})


def wilson(k, n=100, z=1.96):
    p = k / n; d = 1 + z * z / n; c = (p + z * z / (2 * n)) / d; h = z * np.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d; return c - h, c + h


# ── Figure (Section 5): runs converged per optimiser, circuit, target family and E ─────────────────────────────────────
R1 = Path('results/nb1'); E = [8, 12, 16, 24, 32]
RUNS = {'Gradient descent': 'runs_gd.csv', 'Adam': 'runs_adam.csv', 'Levenberg--Marquardt': 'runs_lm.csv'}
D = {}
for name, f in RUNS.items():
    r = pd.read_csv(R1 / f)
    D[name] = {c: tuple([int(((r.arm == c) & (r.family == fam) & (r.E == e) & (r.final_loss <= EPS)).sum()) for e in E]
                        for fam in ('flat', 'decay')) for c in ('serial', 'ancilla')}
col = {'serial': '#c0392b', 'ancilla': '#1f5f9e'}
fig, axs = plt.subplots(1, 3, figsize=(6.75, 1.95), sharey=True)
for ax, (name, dd) in zip(axs, D.items()):
    for circ in ('serial', 'ancilla'):
        for fi, (fam, ls, mk) in enumerate((('flat', '-', 'o'), ('1/k', '--', 's'))):
            k = np.array(dd[circ][fi]); lo, hi = wilson(k); p = k / 100
            ax.errorbar(E, p, yerr=[np.clip(p - lo, 0, None), np.clip(hi - p, 0, None)], color=col[circ], ls=ls, marker=mk, ms=3.2, lw=1.3,
                        capsize=1.5, elinewidth=0.7, label=f'{circ}, {fam} targets', mfc=col[circ] if fam == 'flat' else 'white')
    ax.set_title(name.replace('--', '–')); ax.set_xticks(E); ax.set_ylim(-0.04, 1.04); ax.grid(alpha=.25, lw=.5)
    ax.set_xlabel('encoding budget $E$')
axs[0].set_ylabel('share converged\n(loss $\\leq 10^{-6}$)')
h, l = axs[0].get_legend_handles_labels()
fig.legend(h, l, frameon=False, loc='upper center', ncol=4, bbox_to_anchor=(0.5, 1.0), handlelength=2.2, columnspacing=1.4)
fig.tight_layout(rect=(0, 0, 1, 0.88)); fig.savefig(FIG / 'fig_convergence_v2.pdf'); plt.close(fig)
print('wrote', FIG / 'fig_convergence_v2.pdf', '| counts (flat, 1/k):', D)

# ── Figure (Appendix, NB33 S1): share converged along gradient descent, five starts ────────────────────────────────────
R33 = Path('results/nb33'); CSV = R33 / 'S1_share_converged.csv'
arms = [('minphase', 'minimum phase', '#1b6ca8', '-'), ('kappa', 'small middle', '#2a9d8f', '--'), ('noflip', 'no-flip', '#e9a23b', '-.'),
        ('haar', 'Haar', '#c0392b', '-'), ('allflip', 'near-all-flip', '#555555', ':')]
if all((R33 / f'S1_{a}_{fam}.npz').exists() for a, *_ in arms for fam in ('flat', 'k')):
    rows = []
    for a, *_ in arms:
        for fam in ('flat', 'k'):
            L = np.load(R33 / f'S1_{a}_{fam}.npz')['L']
            rows += [dict(start=a, family=fam, step=500 * i, share=float(v)) for i, v in enumerate((L <= EPS).mean(0))]
    S = pd.DataFrame(rows); S.to_csv(CSV, index=False); print('wrote', CSV)
elif CSV.exists(): S = pd.read_csv(CSV)
else: S = None; print('fig_starts skipped: neither results/nb33/S1_*.npz (archive) nor', CSV)
if S is not None:
    fig, axs = plt.subplots(1, 2, figsize=(6.75, 2.0), sharey=True)
    for ax, (fam, title) in zip(axs, [('flat', 'flat targets'), ('k', '$1/k$ targets')]):
        for a, lab, c, ls in arms:
            s = S[(S.start == a) & (S.family == fam)].sort_values('step')
            ax.plot(np.maximum(s.step.values, 1), s.share.values, color=c, ls=ls, lw=1.4, label=lab)
        ax.set_xscale('log'); ax.set_xlim(400, 5e4); ax.set_title(title); ax.set_xlabel('gradient-descent steps'); ax.grid(alpha=.3, lw=.5)
    axs[0].set_ylabel('share converged'); h, l = axs[0].get_legend_handles_labels()
    fig.legend(h, l, frameon=False, loc='upper center', ncol=5, bbox_to_anchor=(0.5, 1.0), handlelength=2.2, columnspacing=1.4)
    fig.tight_layout(rect=(0, 0, 1, 0.86)); fig.savefig(FIG / 'fig_starts.pdf'); plt.close(fig); print('wrote', FIG / 'fig_starts.pdf')
