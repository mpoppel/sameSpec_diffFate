# Lean formalisation (supplementary material)

Lean 4 (v4.28.0) with Mathlib (v4.28.0, pinned in `lake-manifest.json`). Two libraries:

* `PhaseLocking` (`PhaseLocking.lean`): circuits, Jacobians and data, phase-locking, tangent count, no spare direction
  (paper: Section 3, Appendices A.1–A.10).
* `InitResults` (one file each): rigidity, private fraction, path structure, no-flip identity and branches, readout
  factorisation, gate control and the frame-bound reduction (paper: Theorem 4.1, Section 5, Appendices A.11–A.24).

Proofs were developed with the automated prover Aristotle (up to Nov 2026) and, from Nov 2026, written with the help of a language
model; all are checked by the Lean kernel. No file contains `sorry`, and nothing is added as an axiom. Results the paper cites, and
steps the paper proves by hand, enter as **hypotheses** of the theorems that use them; they are listed below.

## Build

Requires `elan`. Toolchain in `lean-toolchain`.

    lake exe cache get
    lake build
    lake env lean Axioms.lean        # axioms behind every theorem of PhaseLocking named below

Each file of `InitResults` ends with its own `#print axioms` lines, except the rigidity files `Rigid*.lean`, whose axiom checks are
collected in `AxiomsRigid.lean` (`lake env lean AxiomsRigid.lean`). Every line should list only `propext`, `Classical.choice` and
`Quot.sound`.

`bash collect_axioms.sh > axioms_output.txt` re-elaborates every module and collects all of these lines in one file; its output for
this version (480 theorems) is included as `axioms_output.txt`.

## Hypotheses taken from outside

| Hypothesis | Source | Where |
|---|---|---|
| `FejerRieszHyp` | Fejér–Riesz factorisation (Fejér 1916; Riesz 1916) | `PhaseLocking` §12 |
| `GQSPHypMW` | Theorem 3 of Motlagh and Wiebe (2024), in their convention; `GQSPHyp` is derived from it (`gqspHyp_of_MW`) | `PhaseLocking` §12, §25 |
| `SardHyp` | Sard's theorem (Sard 1942), smooth maps ℝⁿ → ℝᵐ | `PhaseLocking` §12 |
| `HaarNullHyp` | null zero sets of real-analytic functions (Mityagin 2020), in charts on SU(d)^m | `PhaseLocking` §12 |
| path expansion of the extreme coefficients (the w^E and w^0 coefficients come only from the two no-flip paths) | proved for the circuit: `PathExpansion.extreme_norm_one`, `extreme_norm_zero` (compiled 19 Nov 2026); together with the w^E relations of `top_coef` (`TopCoef.orth_extreme`, `top_coeff_ab`) every hypothesis of `QSPBranch.no_flip_identity` is discharged in `TopCoef.no_flip_identity_circuit` | `QSPBranch`, `EndGate` |
| Jensen's formula for a polynomial without zeros in the unit disc | **no longer a hypothesis for the circuit**: proved via Mathlib's Mahler measure (`Jensen.lc_eq_exp_avg`, `lc_sq_eq_exp`) and linked to the circuit's a and b, with ‖a‖² = (1+f)/2 and ‖b‖² = (1−f)/2 on the circle (`JensenCircuit.a_sq_on_circle`, `JensenBranch.b_sq_on_circle`) and the circle average written as (2π)⁻¹∫₀^{2π} (`JensenBranch.two_avg_eq`); compiled 20 Nov 2026. `QSPBranch.extreme_pi_ge` still states it as a hypothesis, discharged in `JensenBranch.extreme_pi_ge_circuit` | `QSPBranch` (Cor. 5.3) |
| `‖a_0‖ = ‖a_E‖ ∏ ‖ζ_j‖` (roots of `a`) | proved in `RootFactor.coeff_zero_norm` (compiled 19 Nov 2026); `QSPBranch` keeps it as a hypothesis, which this theorem discharges | `QSPBranch` (Cor. 5.3) |
| integrability of `log((1±f)/2)` | **no longer a hypothesis for the circuit**: `JensenBranch.intervalIntegrable_log` (continuity, from |f| < 1) | `QSPBranch` (Cor. 5.3) |
| the symmetries act on the rows of J by one common isometry; block components of a vanishing combination of generators | **no longer a hypothesis for the circuit**: `RigidCov.cov` (J(g·W) = J(W)·O_g, blocks in SO(3) by `Rg_orth`) and `RigidA11.orbit_inj` | `Rigidity` |
| flip probabilities of Haar gates i.i.d. uniform on [0, 1] | by hand | `InitProduct.slln_log` |

## The paper's circuit and the encoding frame

The circuit-level files (`PathExpansion`, `TopCoef`, `EndGateCircuit`, `JensenCircuit`, `JensenBranch`, `LayerStrip`, `LayerStripFull`,
`NoFlipBook`) work in the encoding frame (`circ id`, diagonal encodings). `FrameLink` (compiled 20 Nov 2026) carries them to the paper's
circuit (`circRX`: R_X encodings, input |0⟩, readout Z) through `PathStructure.circRX_eq_circ`: the paper's f is `FrameLink.fRX`
(`fRX_eq`, `fRX_fourier`), its Π is ∏|⟨+|V_l|+⟩|² (`noFlipProd_reframe`), and Prop 5.2, Cor 5.3(ii) and Lemma A.17 hold for it
(`no_flip_identity_RX`, `extreme_pi_ge_RX`, `total_flip_RX`, `realisations_RX`). a, b, c_n and the roots are those of the reframed
gates, i.e. in the encoding eigenbasis, as in Section 5.2 of the paper.

## Results of the paper and their Lean theorems

Numbering of the paper as submitted.

| Result | Lean |
|---|---|
| Thm 3.1 (Fourier representation) | cited; serial and ancilla cases: `gate_model_eq_design`, `ancillaModel_trig` |
| Lemma 3.2 (model class) (i) | `serial_class_eq`, `ancilla_class_eq` (under `GQSPHyp`; `gqspHyp_of_MW`) |
| Lemma 3.2 (ii) | `serial_generic_full_rank`, `ancilla_generic_full_rank` |
| Prop A.8 (tangent count) | `serial_tangent_rank_le`, `serial_tangent_rank_generic`, `ancilla_tangent_rank_generic` |
| Thm 4.1 (rigidity), first claim: near W the fibre is the gauge orbit | **for the circuit**: `RigidMain.rigid_fibre` (two inverse-function theorems, `RigidCore.fibre_param_mem`; chart on SU(2) `RigidChart`; smoothness and DF onto `RigidSmooth`; gauge action `RigidGauge`, `RigidOrbit`) |
| Thm 4.1, second claim: a gauge rotation multiplies J by an orthogonal matrix | `RigidCov.cov`, `Rg_orth` |
| Thm 4.1, third claim: near W, JJᵀ and the singular values of J depend only on the function | `RigidUniform.rigid_uniform`, `rigid_uniform_charpoly` (implicit-function chart, connected fibres; generic form for any gauge-invariant quantity `inv_uniform_c`) |
| Thm 4.1, infinitesimal form | `Rigidity.ker_eq_of_finrank` |
| Lemma A.18 (private pull) | **for the circuit** (loss on the 2E+1 grid, Parseval-weighted J and r, Lie coordinates): ∇L = (2/V)Jᵀr `PrivatePull.grad_formula`; q = P⊥∇L `private_pull`; along gradient flow dL/dt = −‖∇L‖² ≤ −‖q‖² `descent` (with `flow_loss`, `coeff_hasDerivAt`: ċ = Jθ̇). Abstract core: `SaddleBounds.private_pull_le_grad_rows`, `no_stall`, `descent_ge_private` |
| Lemma 5.1 (private fraction and smallest singular value) | **for the circuit**: σ_min(J) ≤ ‖P⊥J_topᵀ‖₂ ≤ ρ‖J_top‖_F, `PrivatePull.smin_le_private` (σ_min as in `PhaseLocking.sigmaMin`, ρ = `RigidPrivate.pf`; the weights leave ρ unchanged, `ppsq`, `link`). One-row abstract core: `Rigidity.smin_le_private` |
| Prop 5.2 (no-flip identity) | `QSPBranch.top_coef`, `pi_eq_four_squares`, `two_squares_eq`, `no_flip_identity`; **for the circuit, all hypotheses discharged: `TopCoef.no_flip_identity_circuit`** (with `TopCoef.bra_sum_const`, `ket_sum_const`, `top_coeff_state`, `orth_extreme`, `top_coeff_ab`); path expansion: `PathExpansion.state_fourier`, `stateCoeff_zero`, `stateCoeff_last`, `amp_constPath`, `extreme_norm_one`, `extreme_norm_zero`, `Hm_norm_sq`, `pi_eq_four_squares_circuit`; **with the paper's hypothesis c_E ≠ 0** (which makes the four extreme coefficients nonzero, `Prop52.extremes_pos`): `Prop52.no_flip_identity_cE`, R_X: `no_flip_identity_RX_cE`; first equality in the (a,b) convention: `pi_eq_four_squares_ab`, R_X: `pi_eq_four_squares_RX` |
| Prop 5.2, end-gate form | algebra: `EndGate.sum_eq_prod`, `tan_half_add_inv`, `end_gate_sum`, `end_gate_form`, `end_gate_form_tan`; **for the circuit**, |c_E| = ½ Π (2|ψ₀||ψ₁|)(2|W_E[0,0]||W_E[0,1]|): `EndGateCircuit.end_gate_circuit` (with `ta_eq`, `tb_eq`, `row_norm_sq`, `offdiag_norm_eq`, `add_inv_unit`; `bloch_sin_cos` identifies 2|ψ₀||ψ₁| as sin α); with c_E ≠ 0: `Prop52.end_gate_cE` |
| Prop 5.2, log t_a = Σ ε_j λ_j | `RootFactor.sign_form`, `root_choice_signs`; **for the circuit**: `BranchFacts.sign_form_a`, `sign_form_b` |
| Cor 5.3 (extreme branches) | `QSPBranch.add_inv_mono`, `abs_signed_sum_le`, `extreme_branch_value`, `exp_add_exp_ge`, `exp_half_log_four`, `log_one_sub_sq`, `avg_log_one_sub_sq`, `extreme_pi_ge`, `flip_energy_bound`, `flip_le_energy`, `energy_le_ratio`; **(ii) for the circuit on the minimum-phase branch** (unitary gates, c_E ≠ 0, \|f\| < 1, all roots of a and b in the closed disc), no hypothesis from outside: Π ≥ exp(L_f/2) `JensenBranch.extreme_pi_ge_circuit`, total flip Σ log 1/(1−q_l) ≤ −L_f/2 `JensenBranch.total_flip_circuit` (with `JensenCircuit.aPoly`, `circ_eq_eval`, `circ_mem`, `output_eq`, `a_sq_on_circle`, `jensen_circuit`; compiled 20 Nov 2026). Not tied to the circuit: (i), and (ii) on the all-roots-outside branch; the bound ≤ ⟨f²⟩/(2(1−‖f‖²_∞)); **(i) for the circuit on every branch**: Π ≤ Π_max with equality iff a and b each have all roots inside or all outside, `ExtremeMax.pi_le_max`, `pi_eq_max_iff`, exact gap `pi_gap` (Mahler measure on any branch, `mahler_sq`; Vieta `RootFactor.coeff_zero_norm`); **(ii) on every extreme branch**: `ExtremeMax.extreme_pi_ge_any`, `total_flip_any`, last inequality `energy_le_moment` (compiled 20 Nov 2026). Realisability of every root choice (the bound is attained): from the cited GQSP theorem (`GQSPHypMW`) by root flips, `Realise.realise`, `branch_realised`, `flip_realised` (compiled 20 Nov 2026); realising circuits with gates in SU(2): `RealiseSU.cor54_realise_SU`, `cor54_realise_RX_SU`; last inequality of (ii) with ‖f‖²_∞ (attained, < 1): `RealiseSU.sup_attained`, `energy_le_sup`, `energy_le_sup_RX`; R_X forms: `FrameLink2.pi_le_max_RX`, `pi_eq_max_iff_RX`, `extreme_pi_ge_any_RX`, `total_flip_any_RX` |
| Cor 5.3, root factorisation and sign form log t_a = Σ ε_j λ_j | `RootFactor.coeff_zero_norm`, `log_ratio_eq`, `sign_form`, `root_choice_signs` (compiled 19 Nov 2026) |
| Cor 5.4 (the floor) | **for the circuit**: `pi_ge_floor_circuit`, `pi_eq_floor_iff`; paper's circuit: `pi_ge_floor_RX`, `pi_eq_floor_iff_RX` |
| Branch mean of Π (App. A.6) | **for the circuit**: `Cor54.cor54_i` (every realisation of f is a sign vector, with the same c_E by Fourier uniqueness; every sign vector is realised under GQSP; Π on each branch; the mean over all sign vectors); paper's circuit: `cor54_i_RX`; abstract algebra in `QSPBranch.mean_over_signs`; compiled 20 Nov 2026; every sign vector realised with gates in SU(2): `RealiseSU.cor54_realise_SU`, `cor54_realise_RX_SU` |
| Prop 5.5 (branch count) | **for the circuit**: `BranchCount.branch_count_a`, `branch_count_b` via the argument principle for polynomials, k = (2πi)⁻¹∮ p'/p (`logderiv`, `argument`, `kIn_const`); no winding numbers needed; compiled 20 Nov 2026 |
| Lemma A.1 (from J to data) | abstract: `dataJac_eq_design_mul`, `design_gram_eqGrid`, `grid_singular_bounds`; **for the circuit**: J_data = BJ `BridgeData.data_jac_circuit`; BD⁻¹/√n orthogonal `Q_orth`, `Q_orth'`; BJ = √n·Q(DJ) `data_eq_orth`; σ_min, σ_max of BJ are √n times those of DJ `bridge_grid` (with `sigma_orth`, `sigma_smul`); **for the ancilla circuit**: J_data = BJ `BridgeAncilla.data_jac_ancilla`, grid statements `bridge_ancilla` (compiled 24 Nov 2026) |
| Lemma A.2 (genericity) | `genericity` (polynomiality of det JJᵀ as hypothesis, discharged in `serial_generic_full_rank`, `ancilla_generic_full_rank`) |
| Lemma A.3 (stationary points) | `stationary_is_least_squares`, `serial_stationary_is_least_squares`, `ancilla_stationary_is_least_squares` |
| Lemma A.4 (stacked gates) | `stacked_gates_rescale`; Pauli words `pauli_basis_props`, `pauliWord_basis_props` |
| Lemma A.5 (polynomial structure) | `coupling_depth` |
| Lemma A.6 (phase-locking) | `gate_tangent_collinear` (i), `gate_phase_locking` (ii), `gate_tangent_local`, `gate_tangent_trig`, `gate_envelope_trig` (iii); any parameterisation: `phase_locking` |
| Remark A.7 (several qubits) | `multi_qubit_phase_locking`, `multi_qubit_envelopes`, `multi_qubit_envelope_normSq`, `multi_qubit_envelope_shift`, `multi_qubit_adapted_basis`, `multi_qubit_frame_change`, `tangent_span_frame_invariant` |
| Eq. (2) | `gate_coeffJac_factorisation` |
| Cor A.10 (no spare direction) (i) | `gate_readout_rotation`, `serial_readout_mem_span` |
| Cor A.10 (ii) | `serial_no_spare_direction`, `serial_readout_in_kernel`, `serial_no_spare_direction_generic` |
| Cor A.10 (iii) | `serial_no_spare_direction_target`, `serial_critical_targets_null`, `serial_targets_contain_ball` |
| Lemma A.11 (covariance) | **for the circuit**: `RigidCov.cov`, `Rg_orth`, `cov_gram`; ρ: `RigidPrivate.pf_gauge` (ρ as defined in `RigidPrivate.pf`); abstract: `Rigidity.decomp_unique`, `map_orth`, `map_decomp`, `private_norm_map`, `gram_map` |
| Lemma A.12 (orbit dimension) | **for the circuit**: `RigidA11.orbit_inj`; abstract: `Rigidity.generators_independent` |
| Cor A.13 (private fraction and coefficient flow) | ρ: `RigidPrivate.pf_uniform`; JJᵀ = Φ(c): `RigidUniform.gram_fun_of_coeff`; closed equation ċ = −(2/V)Φ(c)(c − c*) along gradient flow: `PrivatePull.coeff_flow` |
| Lemma A.14 (single path) | **for the paper's circuit**: `SinglePath.single_path_RX` (gates in SU(2): c_E = φ₀ φ_E ∏ conj(α_l)², \|φ₀\|, \|φ_E\| ≤ 1, \|c_E\| ≤ Π), with `top_split`, `middle_factor_SU`, `middle_factor_norm` (unitary gates: \|φ_l\| = \|α_l\|²), `end_first_le`, `end_last_le`, `cE_le_pi`; product form from `PathStructure.serial_top_product` |
| Remark A.15 (Haar product) | law of large numbers for abstract i.i.d. variables: `InitProduct.slln_log`; the link to Haar gates and the exact Gamma law are by hand (checked numerically, T1) |
| Prop A.16 (no-flip point) | **for the paper's circuit, at the level of the entries of J**: (i) `NoFlipA16.part_i` (frequencies 0, ±E; \|c_E\| = ½ sin α sin β); (ii) `J_flip`, `J_phase` (a phase change moves only c_E, not c_0), `J_end`, `top_orth`; (iii) `part_iii`; columns of J as first-order path sums `NoFlipJ.gateJ_eq_dcoeff` (with `coeffVec_link`, `gateModel_eq_fRX`); path-sum level: `NoFlipBook.coeff_eq_zero_diag`, `coeff_expand`, `dcoeff_eq_zero`; scalar identities: `NoFlipPoint.tradeoff_low`, `tradeoff_high` |
| Lemma A.17 (realisations of a branch) | **as stated, gates in SU(2), conclusion in terms of the gauge torus G of Thm 4.1 (`RigidGauge.gauge`)**: `StripSU.realisations_SU` (f ≢ ±1 ⇒ a, b ≠ 0: `a_ne_zero`, `b_ne_zero`; phases of determinant one: `expl`, `split_phase`, `bottom_form`, `HZH`); unitary gates, encoding frame, up to a phase per gate: `LayerStripFull.realisations_of_branch`, R_X: `FrameLink.realisations_RX`; core `LayerStrip.strip` |
| Running text: phase of ψ^⊥ | `perp_unit_eq_phase_T`, `perp_phase_invariant`, `envelope_steepest_ascent`, `T_first_column`, `serial_tangent_rank_eq_rank_H` |
| Running text: generality of Def. 3.1 | `genModel_reframe`, `genState_reframe`, `reframe_mem_SU`, `reframe_reframe`, `gateModel_eq_genModel`, `ancillaGateModel_eq_genModel` |
| Running text: readout rotations, spare directions (ancilla ≥ 4E − 2) | `readout_commutant_one_qubit`, `readout_commutant_two_qubits`, `readoutWord_commute`, `readoutWord_linearIndependent`, `readout_rotation_first_order`, `unchanged_directions_finrank`, `serialUnchanged_finrank`, `ancillaUnchanged_finrank`, `serialUnchanged_eq_span`, `ancilla_gate_phase_locking`, `ancillaRotations_finrank_le`, `ancillaRotations_le_unchanged`, `ancilla_spare_ge`, `ancilla_spare_generic` |
| Section 4, ancilla count (fibre 13E + 14, symmetries ≤ 7E + 16, ≥ 6E − 2 non-symmetry fibre directions) | **for tangent directions**: `AncillaCount.ancilla_count` (dim ker J ≥ 13E+14, = at full rank; dim of the symmetry directions ≤ 7E+16; dim(ker J ∩ Sym) + (6E−2) ≤ dim ker J), with `AncillaSym.finrank_encComm`, `finrank_stab`, `finrank_readComm`, `finrank_herm0` |
| Conclusion and Thm 4.1: the hypotheses of Thm 4.1 hold for almost every gate tuple | `AxisGeneric.input_axis_null` (the input state lies on the encoding axis only on a null set: zero set of \|a² − b²\|² in the first column of W_0), `AxisGeneric.rigid_hyp_generic` (rank J = 2E+1 and the axis condition outside a null set; under `HaarNullHyp` and the hypotheses of Lemma 3.2(ii)); compiled 24 Nov 2026 |
| Appendix A conventions and Section 6: several gates per block | `MultiGate.gram_stack` (with t unitary gates per block, J Jᵀ = t · J Jᵀ of the circuit of block products; hence the same rank, left singular vectors and condition number), with `gcv_blocks`, `blocks_perturb`, `Dfun`, `colDir`, `gateJ_stack`, `frame_pair` (from `pauli_frame_invariant`); compiled 24 Nov 2026 |
| Running text (Sec. 3): H = X, M = Z, \|0⟩ without loss of generality | **one qubit**: `Wlog.wlog_frame` (generator and observable Hermitian with square 1 and trace 0, any unit state; fixed V, V_M, V_0 ∈ SU(2); encoding as the matrix exponential e^{−ixH/2}, `encRot_eq`; re-framing a bijection of SU(2)^{E+1}), with `conj_Z`, `conj_invol`, `su_fix`, `state_frame`; compiled 24 Nov 2026 |
| Sec. 5 and Conclusion: \|c_E\| = ½ Π sin α sin β for every circuit; sign form of log t_a, log t_b; same branch ⇒ same JJᵀ | `BranchFacts.end_gate_uncond`, `sign_form_a`, `sign_form_b`, `branch_gram` (with `prod_middle`); compiled 24 Nov 2026 |
| Prop A.16 (iii), the controls as entries of J | `NoFlipControl.control_lo` (rows of c_{E−l}: (sin β \|cos α\|)²), `control_hi` (rows of c_l: (sin α \|cos β\|)²), for a flip at a middle gate l with 2l ≠ E; path sums `dcoeff_lo`, `dcoeff_hi` (with `shape_c`, `shape_f`, `pair_sum`, `amp_c`, `amp_f`, `two_prod`); compiled 24 Nov 2026 |
| Thm A.19 (steering near the no-flip point) | For the circuit with gates in SU(2), E_x the exact average over an equispaced grid of 2E+1 points, G = `NnfLink.GS` the Gram matrix of the moves of all gate coordinates, θ supported on S (θ(l, X) = 0 for l ≥ 1), s = Σ_{l=1}^{E−1} \|β_l\| (`NnfMain.bt`). Bound in Rayleigh form: `NnfMain.nnf_rayleigh` (\|θᵀGθ − ‖θ‖²\| ≤ (s² + τ(s))‖θ‖²). Route: gate in the charge basis `NnfGate`, walk and masses by order `NnfWalk`, `NnfMass` (`bounds_pm`, `bounds_ax`), charge walk `NnfProd` (rows, columns, entries as walks; grid average keeps frequency 0), link to the circuit `NnfLink` (charge matrix of a gate `TU`, θᵀGθ − ‖θ‖² as the average of the cross terms `quad_split`, coefficient bounds `up_bound`, `col_bound`, `entry_bound`), harvest/potential argument `NnfHarvest` (`harvest_total`: zero-sum mass ≤ initial approaching mass + inflows of the changes), row bounds `NnfRows` (`row_up_pm`, `row_up_ax`, `row_down`, `row_mid`, `row_top_pm`, `row_top_ax`; τ as `tau`), Schur test in AM-GM form and assembly `NnfMain` (`schur`, `row_total`). In Π: `NnfCor.s_sq_le` (s² ≤ (E−1) ln(1/Π), Π = ∏_{l=1}^{E−1}\|⟨+\|W_l\|+⟩\|², `bt_sq`: \|β_l\|² = q_l), `nnf_pi` ((1 − u − τ(√u))‖θ‖² ≤ θᵀGθ, u = (E−1) ln(1/Π)), `nnf_threshold` (positive for u < 0.31). Single flip: `NnfSingleAttain.single_flip` (if only middle gate j flips, \|θᵀGθ − ‖θ‖²\| ≤ q_j‖θ‖² for every θ supported on S, with equality for some θ ≠ 0), from `NnfSingle`, `NnfSingleMain.single_upper`, `NnfSingleAttain.single_attain`; compiled 1 Dec 2026. By hand: Rayleigh form ⇒ singular values / operator norm; grid average = ∫dx/2π; D_S has the image of D; τ(s) = 8s³/3 + O(s⁴) |
| Cor A.20 (corner identity) | One qubit with d inputs, each encoded E times by R_X(x_{inp l}) at positions l = 1, …, dE in any order, gates in SU(2), input \|0⟩, readout Z. `CornerIdentity.corner_identity`: for s ∈ {±1}^d and every family c with f(x) = Σ_{k∈[−E,E]^d} c_k e^{ik·x}, \|c_{sE}\| = ½ Π_s sin α sin β (Π_s, sin α, sin β as in the paper; sin α, sin β in the encoding basis as for `end_gate_uncond`). Steps: restriction to the diagonal x = s t (`restrict_circuit`, `circP_sign`; R_X(−x) = Z R_X(x) Z), middle factors `mid_factor`, end factors `end_first`, `end_last`, then `BranchFacts.end_gate_uncond`. `CornerExpansion.fd_expansion`: such a family c exists (so the statement is not vacuous); compiled 1 Dec 2026 |
| Prop A.21 (readout factorisation) (ii) | `ReadoutFactor.readout_bounds`: κ_D ρ_R ≤ ρ(J) ≤ ρ_R/κ_D for J = R(QG), ρ_R = ρ(RQ), κ_D = σ_min(G)/σ_max(G) (σ as in `PhaseLocking`), σ_min(G) > 0 and top rows of RQ not zero; general form `priv_mul_bounds` (s‖u‖ ≤ ‖Gᵀu‖ ≤ S‖u‖); ρ for any row split `priv`, equal to `RigidPrivate.pf` for the circuit by definition (`pf_eq_priv`); compiled 30 Nov 2026. By hand: that σ_min(G), σ_max(G) are σ_r(D), σ_1(D) for Q with orthonormal columns |
| Prop A.21, ρ_R independent of Q | `ReadoutFactor.readout_basis` (ρ(R(QO)) = ρ(RQ) for orthogonal O), from `priv_orth` |
| Prop A.23 (gate control) | For the circuit with gates in SU(2), ⟨·⟩ = E_x the exact average over an equispaced grid, columns of D the derivatives of the state along s ↦ W_l exp(isg). `StateGram`: operator form of the circuit, telescoping `preOp_update`, tangents `tangent_mid`/`tangent_last`, h-representation `gram_hrep`. `GramAverage.gram_eq` (G entries = E_x[(Ad(Q_l)⁻¹g)·(Ad(Q_m)⁻¹g′)]), `gram_00` (G_00 = I), `gram_mid` (G_mid entries via P_l). `GateControl.gate_coords` (per-gate identity Ad(P)⁻¹(aY+bZ) = (−2Im(γsf), Re(γs²+conj(γf²)), Im(γs²+conj(γf²)))), `rayleigh` (θᵀG_midθ = Q(√2c)), `rayleigh_c` (= 2Q(c)), `norm_gam` (‖θ‖ = ‖√2c‖), `lamMin_mid` (λ_min(G_mid) = inf over unit c of Q); compiled 30 Nov 2026. By hand: Rayleigh form ⇒ equal spectra; grid average = ∫dx/2π |
| Thm A.22 (readout privacy, extreme branches) | For any a, b of degree ≤ E (E ≥ 1) with \|a\|² + \|b\|² = 1 on \|w\| = 1; ρ_R = `ReadoutFactor.priv` of R·Q for every Q with QᵀQ = 1 spanning 𝒜(a,b); ⟨·⟩ the unit-circle average; c_E the top Fourier coefficient of f. `PrivacyExtreme.part_i` ((i), for every θ), `PrivacyExtreme.part_ii` ((ii)). Steps: `ExtremeOnto.coprime`, `ker_Sa`, `range_Sa`, `dim_allowed` (Step 0, dim 𝒜 = 2E+3); `CircleTools.allowed_iff`, `parseval_P`; `PrivateMove.private_move` (Steps 1–3, via the mean-value property); `PrivacyBound.num_ge`, `priv_ge`, `top_norm_le` (Steps 4–5); `ReadoutRows.cval_top`, `top_norm`, `rows_eq`, `coeff_sum_le_one`; `ExtremeFacts.cE_eq`, `unit_rel`, `jensen_sum`; `PrivacyMoves.move`; `PrivacyBound.part_ii_arith`; compiled 30 Nov 2026 |
| Cor A.24 (frame-bound reduction) | ⟨·⟩ as the exact average over an equispaced grid of N points. (i) `GateBounds.cor_i`: Q(c) ≥ (A_S − σ_F)₊² ‖c‖² for every c, with A_S², σ_F² the infimum/supremum of the Rayleigh quotients ⟨\|s_c\|²⟩, ⟨\|f_c\|²⟩ (the extreme eigenvalues of the two Gram matrices); general form `Q_ge_frame`, reverse triangle inequality `rev_tri`, Cauchy–Schwarz `normSq_sum_le`. (ii) `GateBounds.cor_ii`: λ_min([[I, C], [Cᵀ, G_mid]]) ≥ min(1, λ) − c for every λ with λ‖w‖² ≤ wᵀG_mid w and every c with \|aᵀCw\| ≤ c‖a‖‖w‖ (λ_min as the infimum of the Rayleigh quotient), with `block_form`, `block_bound`; compiled 30 Nov 2026. (i) for the circuit: `GateControl.cor_i_circuit` (θᵀG_midθ ≥ (A_S − σ_F)₊²‖θ‖²) and `lamMin_mid_ge` (λ_min(G_mid) ≥ (A_S − σ_F)₊², E, N ≥ 1), with s_k = ⟨+\|P_k\|+⟩, f_k = ⟨+\|P_k\|−⟩ |

Not used by the paper: `LinSlow`; in `SaddleBounds`, `top_slope_le`, `curvature_sum_sq`, `curvature_bound`, `escape_steps`; and in `InitBridge`, `InitProduct`, `PathStructure` everything not named above.

## Not formalised (by hand, checked numerically)

In Theorem A.19 the step from the Rayleigh form to the singular values of D_S and to ‖D_SᵀD_S − I‖, that D_S has the image of D, and the
expansion of τ; Proposition A.21 (i) and (iii) and the
identification of σ_min(G), σ_max(G) with σ_r(D), σ_1(D); the link from a circuit's (a, b) to the hypotheses of Theorem A.22 (|a|² + |b|² = 1 is in `JensenCircuit`, `JensenBranch`); in Proposition A.23 the
step from the Rayleigh form to equal spectra; the equality of the equispaced-grid average with ∫dx/2π (Theorem A.19, Proposition A.23,
Corollary A.24). Their numerical checks are listed
in Table 5 of the paper.

## Conventions

- **Frames in `PathExpansion`/`TopCoef`.** Gates are in the encoding frame of `PathStructure` (`circRX_eq_circ` converts from the
  R_X circuit; the last block of `reframe` carries H), so the circuit's output state is the paper's (u, v): a_E = c_0(0), b_E = c_0(1),
  a_0 = c_E(0), b_0 = c_E(1). `pi_eq_four_squares_circuit` states the same identity after one more H (the norms are unchanged).

- **Circuits** are formalised at the level of gates: L + 1 blocks of `tbl` gates in SU(2) (serial) or SU(4) (ancilla), encoding
  R_X(x), readout Z. `L` is the paper's E.
- **Jacobian.** J (`gateJ`, `ancillaJ`) is the derivative of the Fourier coefficients in Lie-algebra coordinates at the current gates,
  along the curves G_i exp(isP) = G_i (cos s · I + i sin s · P), P² = I.
- **Parameterisation.** In Lemma A.6 a parameter enters its gate through any differentiable curve of unitaries.
- **Time reversal.** Lean's T(z_0, z_1) = (−conj z_1, conj z_0) is −iσ_y 𝒞; the paper's ψ^⊥ is −Tψ (`Tpaper_eq_neg_T`); h_j and μ each
  change sign with it, conj(h_j) μ does not (`envelope_product_sign_invariant`).
- **Spare directions** are stated without subtraction: for the ancilla circuit dim(K ∩ R) + 4E ≤ dim K + 2, with K the directions
  that leave f unchanged to first order and R the readout rotations.
- **Corollary A.10 (iii)**: a target is identified with its coefficient vector in ℝ^{2E+1}; the number of gates per block is fixed.

## History

- Nov 2026: parallel circuit removed (former Proposition 4.4(iii), Part E of Section 24) with the paper's parallel circuit;
  the two-qubit Pauli-word helpers it shared with Section 24 stay in Section 22 of `PhaseLocking.lean`.
- 30 Nov 2026: `ReadoutFactor` (Proposition A.21(ii)) and `SpinorIdentities` (algebraic steps of Proposition A.23) and `GateBounds` (Corollary A.24) added.
- 30 Nov 2026 (later): `StateGram`, `GramAverage`, `GateControl` — Proposition A.23 for the circuit (Rayleigh form) and Corollary A.24(i) for the circuit; the paper's proof of A.23 switched to the per-gate identity, so `SpinorIdentities` no longer backs a paper result (optional extra).
- 30 Nov 2026 (later): Theorem A.22 — `PrivacyBound`, `ExtremeOnto`, `CircleTools`, `PrivateMove`, `ReadoutRows`, `ExtremeFacts`, `PrivacyMoves`, `PrivacyExtreme`.
- 1 Dec 2026: Corollary A.20 in several dimensions — `CornerIdentity`, `CornerExpansion`.
- 1 Dec 2026 (later): Theorem A.19 — `NnfGate`, `NnfWalk`, `NnfMass`, `NnfHarvest`, `NnfRows`, `NnfProd`, `NnfLink`, `NnfMain`, `NnfCor` (bound, bound in Π, threshold 0.31) and `NnfSingle`, `NnfSingleMain`, `NnfSingleAttain` (single flip: equality).
