# Same Spectrum, Different Fate — code, results and Lean formalisation

Code, results and Lean formalisation for the paper (arXiv:2610.21778). Everything below runs from this folder; nothing has to be installed into it.

```
code/                 shared modules (phaselock_core.py: circuits, targets, optimisers, statistics; the helper modules of the
                      notebooks) and four scripts: tables_exact.py, tables_data.py, figures.py, screen_realdata.py
notebooks/main/       nb1_geometry (exact loss, Section 5), nb2_practice (data, Section 6)
notebooks/mechanism/  NB21–NB24, NB26–NB30 (mechanism; appendix "Experimental details", protocol table)
notebooks/validation/ NB31–NB42 (appendix "Validation and confirmatory experiments")
results/<notebook>/   result files (CSV, TXT, a few PDFs) written by the notebooks
data/                 the three real series (nottem, gasprice, ibmclose, from Rdatasets) and the result of the screen
lean/                 Lean 4 project with the formalised proofs; see lean/README.md
```

Binary result files (`.npz`, `.pkl`; about 67 MB: saved gates, loss curves, end points) are attached to the release of this repository
as `results_archive.zip`, listed in its `FILES.md`. Unpacking it into this folder puts every file where the notebooks expect it. The tables
and figures of the paper do not need it.

## Tables and figures of the paper

From the result files alone (no circuit is run; a few seconds):

    python code/tables_exact.py     # Section 5 and appendix: tables/tab_rates_exact.tex, tab_gd_budget.tex, ... and exact_text_numbers.txt
    python code/tables_data.py      # Section 6 and appendix: tables/tab_real.tex, tab_budget.tex, tab_screen.tex, ...
    python code/figures.py          # figures/fig_convergence_v2.pdf (Section 5), figures/fig_starts.pdf (NB33 S1)

One criterion is used throughout: a run converges (is at the optimum) if its final loss, relative to the target variance, is at most
10⁻⁶. The two schematic figures (no-flip tree, coupling) are drawings without data.

## Notebooks

Each notebook starts with a cell added for this supplement: it makes this folder the working directory and puts `code/` on the
import path, so a notebook can be opened from anywhere inside the folder. Notebooks are resumable: a part whose result files exist is
read, not rerun; delete a result folder to rerun it. Many notebooks have a quick mode (`RUN_MODE = 'quick'` or `Q = True` in the first
code cell) that runs every cell at a small size in minutes. The notebooks contain their outputs from the runs reported in the paper.

| Notebook | Paper | Content |
|---|---|---|
| nb1_geometry | Section 5; appendix tables | exact loss: gradient descent, Adam, Levenberg–Marquardt; conditioning along gradient descent; end points |
| nb2_practice | Section 6; appendix tables | data: learning-rate tuning, evaluation, Levenberg–Marquardt on the same runs, checks of learning rate and step budget |
| NB21 | protocol table | two phases of training; the private fraction predicts the outcome |
| NB22–NB24 | protocol table | starts and the recipe (exploratory, shared seeds) |
| NB26 | protocol table | Hessian at the stall points; kicks |
| NB27 | protocol table | target vs start; scaled top coefficient |
| NB28 | protocol table | QSP oracle; low-pass start; basins |
| NB29 | protocol table | sample density; spare depth |
| NB30 | protocol table | designed end gates (NB22's seeds, paired) |
| NB31 | validation: optimisers, precision and boosts | optimisers, precision, boosts, fresh seeds, steps |
| NB32 | validation: branch picture; rigidity; readout factorisation | branches across E, rigidity at E = 24, the points of the readout checks |
| NB33 (two notebooks) | validation: theory checks T1–T6, starts S1, branch picture D2, cures on data D1 | nb33_gaps_starts_data, nb33_t6 |
| NB34 | validation: logging and budgets (A), the no-flip start (B1), flip-amplitude sweep (B2), uniqueness (C) | |
| NB35, NB36 | validation: uniform angles, the band below the top, corners; the band at 80 digits | |
| NB37 | validation: checks of running-text statements C1–C6 | |
| NB38 | validation: stacking under Adam | |
| NB39 | validation: the readout factorisation | |
| NB40 | validation: gate control at large E | |
| NB41 | validation: checks of the readout-privacy theorem, gate control and the frame-bound reduction | |
| NB42 | validation: checks of the theorem on steering near the no-flip point | |

Numbering is chronological. Exploratory notebooks that the paper does not use (NB3–NB20, NB25) are not included; numbers in the
notebooks' own text that refer to them are kept as written. Predictions marked as pre-registered were written into the notebook before
its run and are kept unchanged.

`code/screen_realdata.py` is the screen of real-world series that selected gasprice and ibmclose (Nottingham was fixed beforehand). It
downloads its candidates from Rdatasets into `./cache` and writes `data/screening_results.csv`; it is the only part that needs the
network. The notebooks read the three series from `data/` (they download them only if a file is missing).

## Environment

Python 3.10 or later with `numpy`, `scipy`, `pandas`, `matplotlib`, `mpmath` and `jax` (64-bit floats are switched on in
`phaselock_core.py`); see `requirements.txt`. Simulation is exact statevector simulation in float64.

| Notebooks | Hardware | JAX |
|---|---|---|
| nb1_geometry: optimiser runs | GPU | 0.11.2 |
| nb1_geometry: analysis; nb2_practice | laptop CPU (Apple MacBook Pro, M2, 16 GB) | 0.6.2 |
| NB21–NB24, NB26–NB32, NB39, NB40 | GPU | 0.11.2 |
| NB33–NB35, NB38 | GPU | 0.11.2 |
| NB36, NB37, NB41, NB42 (NumPy and mpmath only) | laptop CPU | — |

Most notebooks state their approximate run time in their first cell.
