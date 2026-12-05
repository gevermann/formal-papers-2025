module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import Papers.arxiv_2511_08278.PSCUpdate
public import Papers.arxiv_2511_08278.HomAchievability
import Mathlib.Algebra.Field.ZMod

/-!
# Complete Fundamental-Limit Characterization and Examples for RDCDS

Synthesis of the information-theoretic converse bounds (`Converse.lean`), closed-form linear
programming evaluations (`LPBounds.lean`), and operational Cauchy-staircase achievability schemes
for both the heterogeneous partially storage-constrained regime (`PSCUpdate.lean`, $S < K_c$) and
the homogeneous regime (`HomAchievability.lean`, $K_c \le S$), together with concrete
intended-domain instantiations (including the Section V-A motivating example over $\mathbb{F}_q$
with $q \ge 15$, witnessed concretely over $\mathbb{F}_{17}$) and Section V-B source-erratum
witnesses under standard Lean axioms (`arXiv:2511.08278v1`,
`rdcds.tex`).

## Main declarations

- **Unified scheme parameters**: `schemeL`, `schemeL_def`, `schemeL_pos`, `schemeMinFieldSize`,
  `schemeMinFieldSize_def`.
- **Unified operational achievability**: `hasUpdateThreshold_achievability`,
  `trajectory_achievability`.
- **Main results**: `theorem_1_complete`, `remark_1_homogeneous`.
- **Concrete intended-domain instantiations**: `motivating_example_achievability`,
  `motivating_example_inhabited_q17` ($(N, R_r, K_c, S) = (7, 5, 6, 2)$),
  `homBenchParams`, `homogeneous_example_achievability`, `homogeneous_example_inhabited_q11`
  ($(N, R_r, K_c, S) = (5, 4, 2, 3)$).
- **Section V-B source-erratum witnesses**: `erratum_update_G1_G2_nonpositive_witness`,
  `erratum_alg2_row_index_witness`, `erratum_update_case2_zero_padding_witness`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section III (`Main Results`): `theorem_1_complete`,
  `hasUpdateThreshold_achievability`, `trajectory_achievability`.
- Section III: `remark_1_homogeneous`.
- Section V-A (`Motivating Example`, $(N, R_r, K_c, S) = (7, 5, 6, 2)$, $L = 36$, $q \ge 15$):
  `motivating_example_achievability`, `motivating_example_inhabited_q17`.
- Section V-B (`General Scheme`): `erratum_update_G1_G2_nonpositive_witness`,
  `erratum_alg2_row_index_witness`, `erratum_update_case2_zero_padding_witness`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of the Section V-B formula
discrepancies witnessed here and in `LPBounds.lean` and `StaircaseSchemes.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2511_08278

universe u v s w

/-! ### 1. Unified Scheme Parameters and Achievability -/

section UnifiedAchievability

/-- Canonical message length `L` selected by the Cauchy-staircase achievability scheme for any
recoverable RDCDS parameter tuple `p` (`p.S < p.R_r ∨ p.K_c ≤ p.R_r`). -/
def schemeL (p : RDCDSParams) (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r) : ℕ :=
  if hSKc : p.S < p.K_c then
    ({ toRDCDSParams := p, hSKc := hSKc, hSRr := hfeas.elim id (lt_of_lt_of_le hSKc) } :
      PSCParams).canonicalL
  else
    ({ toRDCDSParams := p, hKcS := le_of_not_gt hSKc,
       hKcRr := hfeas.elim (fun h ↦ (le_of_not_gt hSKc).trans h.le) id } : HomParams).canonicalL

/-- Definitional unfolding of `schemeL`. -/
lemma schemeL_def (p : RDCDSParams) (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r) :
    schemeL p hfeas =
      if hSKc : p.S < p.K_c then
        ({ toRDCDSParams := p, hSKc := hSKc, hSRr := hfeas.elim id (lt_of_lt_of_le hSKc) } :
          PSCParams).canonicalL
      else
        ({ toRDCDSParams := p, hKcS := le_of_not_gt hSKc,
           hKcRr := hfeas.elim (fun h ↦ (le_of_not_gt hSKc).trans h.le) id } :
          HomParams).canonicalL := rfl

/-- The canonical message length `schemeL p hfeas` is positive. -/
theorem schemeL_pos (p : RDCDSParams) (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r) :
    0 < schemeL p hfeas := by
  rw [schemeL_def]; split_ifs with hSKc
  · exact PSCParams.canonicalL_pos _
  · exact HomParams.canonicalL_pos _

/-- Minimum finite-field cardinality `N + β₁` required by the Cauchy-staircase achievability scheme
for any recoverable RDCDS parameter tuple `p`. -/
def schemeMinFieldSize (p : RDCDSParams) (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r) : ℕ :=
  if hSKc : p.S < p.K_c then
    p.N + (PSCParams.mk p hSKc (hfeas.elim id (lt_of_lt_of_le hSKc))).spec₁.R_rows
  else
    p.N + (HomParams.mk p (le_of_not_gt hSKc)
      (hfeas.elim (fun h ↦ (le_of_not_gt hSKc).trans h.le) id)).specHom.R_rows

/-- Definitional unfolding of `schemeMinFieldSize`. -/
lemma schemeMinFieldSize_def (p : RDCDSParams) (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r) :
    schemeMinFieldSize p hfeas =
      if hSKc : p.S < p.K_c then
        p.N + (PSCParams.mk p hSKc (hfeas.elim id (lt_of_lt_of_le hSKc))).spec₁.R_rows
      else
        p.N + (HomParams.mk p (le_of_not_gt hSKc)
          (hfeas.elim (fun h ↦ (le_of_not_gt hSKc).trans h.le) id)).specHom.R_rows := rfl

/-- **Unified update-threshold achievability**: across both the heterogeneous (`S < K_c`) and
homogeneous (`K_c ≤ S`) regimes, the update threshold `R_u = p.N - p.omega + X` is operationally
achievable for every `X ≤ p.omega` whenever `p.L = schemeL p hfeas` and
`schemeMinFieldSize p hfeas ≤ Fintype.card F`. -/
theorem hasUpdateThreshold_achievability (p : RDCDSParams) {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r) (hL : p.L = schemeL p hfeas)
    (hcard : schemeMinFieldSize p hfeas ≤ Fintype.card F) {X : ℕ} (hX : X ≤ p.omega) :
    HasUpdateThreshold p F X (p.N - p.omega + X) := by
  by_cases hSKc : p.S < p.K_c
  · let hp : PSCParams :=
      { toRDCDSParams := p, hSKc := hSKc, hSRr := hfeas.elim id (lt_of_lt_of_le hSKc) }
    have hL' : hp.toRDCDSParams.L = hp.canonicalL := by
      simpa [schemeL_def, hSKc, hp] using hL
    have hcard' : hp.toRDCDSParams.N + hp.spec₁.R_rows ≤ Fintype.card F := by
      simpa [schemeMinFieldSize_def, hSKc, hp] using hcard
    exact psc_hasUpdateThreshold hp hL' hcard' hX
  · let hp : HomParams :=
      { toRDCDSParams := p, hKcS := le_of_not_gt hSKc,
        hKcRr := hfeas.elim (fun h ↦ (le_of_not_gt hSKc).trans h.le) id }
    have hL' : hp.toRDCDSParams.L = hp.canonicalL := by
      simpa [schemeL_def, hSKc, hp] using hL
    have hcard' : hp.toRDCDSParams.N + hp.specHom.R_rows ≤ Fintype.card F := by
      simpa [schemeMinFieldSize_def, hSKc, hp] using hcard
    exact hom_hasUpdateThreshold hp hL' hcard' hX

/-- **Unified infinite-horizon operational trajectory achievability**: across both the
heterogeneous (`S < K_c`) and homogeneous (`K_c ≤ S`) regimes, for any infinite request schedule
`ops : ℕ → OpSpec p`, there exists a probability space and an `RDCDSTrajectory` simultaneously
achieving the optimal download cost `minDownloadLP` on every read, the optimal upload cost
`minUploadLP` on every update, `p.omega`-security at every time slot `t`, and the unconstrained
server storage bound `(1 - S / K_c) * L` (when `S < K_c`) or `L / K_c` (when `K_c ≤ S`) at every
time slot `t`. -/
theorem trajectory_achievability (p : RDCDSParams) {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r) (hL : p.L = schemeL p hfeas)
    (hcard : schemeMinFieldSize p hfeas ≤ Fintype.card F) (ops : ℕ → OpSpec p) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
      (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
      (traj : RDCDSTrajectory.{u, u, u, u} p F Ω P Storage),
      (∀ t : ℕ, (ops t).matchesOptimal (traj.step t)) ∧
      (∀ t : ℕ, ∀ 𝒳 : Finset (Fin p.N), 𝒳.card = p.omega →
        mutualInfoRV (fun ω (n : 𝒳) ↦ (traj.state t).stor n.1 ω) (traj.state t).msg P = 0) ∧
      (∀ t : ℕ, ∀ n : Fin p.N, p.S ≤ n.1 →
        shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤
          if p.S < p.K_c then (1 - (p.S : ℝ) / p.K_c) * p.L else (p.L : ℝ) / p.K_c) := by
  by_cases hSKc : p.S < p.K_c
  · let hp : PSCParams :=
      { toRDCDSParams := p, hSKc := hSKc, hSRr := hfeas.elim id (lt_of_lt_of_le hSKc) }
    have hL' : hp.toRDCDSParams.L = hp.canonicalL := by
      simpa [schemeL_def, hSKc, hp] using hL
    have hcard' : hp.toRDCDSParams.N + hp.spec₁.R_rows ≤ Fintype.card F := by
      simpa [schemeMinFieldSize_def, hSKc, hp] using hcard
    obtain ⟨Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj, hopt, hsec, hstor⟩ :=
      psc_trajectory_achievability hp hL' hcard' ops
    refine ⟨Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj, hopt, hsec, fun t n hn ↦ ?_⟩
    rw [ite_eq_left hSKc]
    exact hstor t n hn
  · let hp : HomParams :=
      { toRDCDSParams := p, hKcS := le_of_not_gt hSKc,
        hKcRr := hfeas.elim (fun h ↦ (le_of_not_gt hSKc).trans h.le) id }
    have hL' : hp.toRDCDSParams.L = hp.canonicalL := by
      simpa [schemeL_def, hSKc, hp] using hL
    have hcard' : hp.toRDCDSParams.N + hp.specHom.R_rows ≤ Fintype.card F := by
      simpa [schemeMinFieldSize_def, hSKc, hp] using hcard
    obtain ⟨Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj, hopt, hsec, hstor⟩ :=
      hom_trajectory_achievability hp hL' hcard' ops
    refine ⟨Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj, hopt, hsec, fun t n _ ↦ ?_⟩
    rw [ite_eq_right hSKc]
    exact hstor t n

end UnifiedAchievability

/-! ### 2. Main Characterization Theorem and Homogeneous Reduction Remark -/

section MainResults

/-- **Complete Characterization of Fundamental Limits of Partially Storage-Constrained RDCDS**:
combines the information-theoretic converse bounds on update threshold `R_u`, steady-state
normalized download cost `C_r`, and normalized upload cost `C_u` with simultaneous operational
achievability across all time slots `t ∈ ℕ` in both the heterogeneous (`S < K_c`) and homogeneous
(`K_c ≤ S`) regimes. -/
theorem theorem_1_complete (p : RDCDSParams) (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    (∀ X R_u : ℕ, HasUpdateThreshold p F X R_u → p.N - p.omega + X ≤ R_u) ∧
    (∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Storage : Fin p.N → Type s} [∀ n, Fintype (Storage n)]
      [∀ n, MeasurableSpace (Storage n)] [∀ n, MeasurableSingletonClass (Storage n)]
      (traj : RDCDSTrajectory.{u, v, s, w} p F Ω P Storage) (t₀ : ℕ),
      SteadyStateAt traj t₀ →
      ∀ t : ℕ, t₀ < t →
      ∀ {Download : Fin p.N → Type w} [∀ n, Fintype (Download n)]
        [∀ n, MeasurableSpace (Download n)] [∀ n, MeasurableSingletonClass (Download n)]
        (r : ReadStep (traj.state t) (traj.state (t + 1)) Download),
        minDownloadLP p r.drop ≤ r.downloadCost) ∧
    (∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Storage : Fin p.N → Type s} [∀ n, Fintype (Storage n)]
      [∀ n, MeasurableSpace (Storage n)] [∀ n, MeasurableSingletonClass (Storage n)]
      {st₀ st₁ : StorageState p F Ω P Storage}
      {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
      [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
      (u : UpdateStep st₀ st₁ Upload),
      minUploadLP p u.drop u.X ≤ u.uploadCost) ∧
    (∀ (hfeas : p.S < p.R_r ∨ p.K_c ≤ p.R_r),
      p.L = schemeL p hfeas →
      schemeMinFieldSize p hfeas ≤ Fintype.card F →
      (∀ X : ℕ, X ≤ p.omega → HasUpdateThreshold p F X (p.N - p.omega + X)) ∧
      (∀ ops : ℕ → OpSpec p,
        ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
          (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
          (traj : RDCDSTrajectory.{u, u, u, u} p F Ω P Storage),
          (∀ t : ℕ, (ops t).matchesOptimal (traj.step t)) ∧
          (∀ t : ℕ, ∀ 𝒳 : Finset (Fin p.N), 𝒳.card = p.omega →
            mutualInfoRV (fun ω (n : 𝒳) ↦ (traj.state t).stor n.1 ω)
              (traj.state t).msg P = 0) ∧
          (∀ t : ℕ, ∀ n : Fin p.N, p.S ≤ n.1 →
            shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤
              if p.S < p.K_c then (1 - (p.S : ℝ) / p.K_c) * p.L else (p.L : ℝ) / p.K_c))) := by
  refine ⟨fun _ _ h ↦ updateThreshold_ge h,
    fun traj t₀ hss t ht _ _ _ _ r ↦ downloadCost_ge_minDownloadLP hss ht r,
    fun u ↦ uploadCost_ge_minUploadLP u,
    fun hfeas hL hcard ↦ ⟨fun _ hX ↦ hasUpdateThreshold_achievability p hfeas hL hcard hX,
      fun ops ↦ trajectory_achievability p hfeas hL hcard ops⟩⟩

/-- **Homogeneous-regime reduction (`K_c ≤ S`, `K_c ≤ R_r`)**: when at least `K_c` servers are
storage-constrained, `Ω = R_r - K_c`, the update threshold bound simplifies to
`R_u ≥ N - R_r + K_c + X`, the download and upload linear-programming optima collapse to the
closed-form homogeneous formulas `(N - |D|) / (N - R_r + K_c - |D|)` and
`(N - |D|) / (R_r - X - |D|)`, and the homogeneous Cauchy-staircase scheme achieves all bounds
simultaneously with uniform `L / K_c` storage at every server. -/
theorem remark_1_homogeneous (hp : HomParams) (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    let p := hp.toRDCDSParams
    p.omega = p.R_r - p.K_c ∧
    (∀ X R_u : ℕ, HasUpdateThreshold p F X R_u → p.N - p.R_r + p.K_c + X ≤ R_u) ∧
    (∀ D : Finset (Fin p.N), D.card ≤ p.N - p.R_r →
      minDownloadLP p D =
        ((p.N : ℝ) - D.card) / ((p.N : ℝ) - p.R_r + p.K_c - D.card)) ∧
    (∀ D : Finset (Fin p.N), ∀ X : ℕ, D.card + X ≤ p.omega →
      minUploadLP p D X = ((p.N : ℝ) - D.card) / ((p.R_r : ℝ) - D.card - X)) ∧
    (p.L = hp.canonicalL → p.N + hp.specHom.R_rows ≤ Fintype.card F →
      (∀ X : ℕ, X ≤ p.omega → HasUpdateThreshold p F X (p.N - p.R_r + p.K_c + X)) ∧
      (∀ ops : ℕ → OpSpec p,
        ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
          (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
          (traj : RDCDSTrajectory.{u, u, u, u} p F Ω P Storage),
          (∀ t : ℕ, (ops t).matchesOptimal (traj.step t)) ∧
          (∀ t : ℕ, ∀ 𝒳 : Finset (Fin p.N), 𝒳.card = p.omega →
            mutualInfoRV (fun ω (n : 𝒳) ↦ (traj.state t).stor n.1 ω)
              (traj.state t).msg P = 0) ∧
          (∀ t : ℕ, ∀ n : Fin p.N,
            shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤
              (p.L : ℝ) / p.K_c))) := by
  intro p
  have hω : p.omega = p.R_r - p.K_c := hp.omega_eq
  have hthresh_eq : ∀ X : ℕ, p.N - p.omega + X = p.N - p.R_r + p.K_c + X := fun X ↦ by
    have := hp.hKcRr; have := hp.toRDCDSParams.hRr_le
    dsimp only [p] at hω ⊢; omega
  refine ⟨hω,
    fun X R_u h ↦ (hthresh_eq X) ▸ updateThreshold_ge h,
    fun D hD ↦ minDownloadLP_eq_of_ge hp.hKcS hp.hKcRr hD,
    fun D X hDX ↦ minUploadLP_eq_of_ge hp.hKcS hp.hKcRr hDX,
    fun hL hcard ↦ ⟨fun X hX ↦ (hthresh_eq X) ▸ hom_hasUpdateThreshold hp hL hcard hX,
      fun ops ↦ hom_trajectory_achievability hp hL hcard ops⟩⟩

end MainResults

/-! ### 3. Concrete Intended-Domain Instantiations (Motivating Example & Homogeneous Benchmark) -/

section ConcreteBenchmarks

/-- **Motivating Example Achievability (`(N, R_r, K_c, S) = (7, 5, 6, 2)`, `L = 36`, `q ≥ 15`)**:
instantiates the heterogeneous Cauchy-staircase scheme over any finite field `F` with
`15 ≤ Fintype.card F`, certifying `Ω = 2`, the tight update threshold `R_u = 6` at `X = 1`, the
exact motivating-example read cost `C_r = 5 / 3` for dropout server `{2}` (1-indexed server `3`),
the exact motivating-example update cost `C_u = 9 / 4` for dropout server `{0}` (1-indexed server
`1`) and `X = 1`, and an infinite operational trajectory executing both steps while satisfying
`2`-security, constrained storage `≤ 6` (`1 / 6` of `L`), and unconstrained storage `≤ 24` (`2 / 3`
of `L`) at every time slot. -/
theorem motivating_example_achievability {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (hq : 15 ≤ Fintype.card F) :
    let p := motExPSC.toRDCDSParams
    let D_read : Finset (Fin p.N) := {⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 4))⟩}
    let D_upd : Finset (Fin p.N) := {⟨0, Nat.zero_lt_succ 6⟩}
    p.omega = 2 ∧
    HasUpdateThreshold p F 1 6 ∧
    minDownloadLP p D_read = 5 / 3 ∧
    minUploadLP p D_upd 1 = 9 / 4 ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
      (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
      (traj : RDCDSTrajectory.{u, u, u, u} p F Ω P Storage),
      (OpSpec.read D_read (by decide)).matchesOptimal (traj.step 0) ∧
      (OpSpec.update D_upd 1 (by rw [motExPSC.omega_eq]; decide)).matchesOptimal (traj.step 1) ∧
      (∀ t : ℕ, ∀ 𝒳 : Finset (Fin p.N), 𝒳.card = 2 →
        mutualInfoRV (fun ω (n : 𝒳) ↦ (traj.state t).stor n.1 ω)
          (traj.state t).msg P = 0) ∧
      (∀ t : ℕ, ∀ n : Fin p.N, n.1 < 2 →
        shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤ 6) ∧
      (∀ t : ℕ, ∀ n : Fin p.N, 2 ≤ n.1 →
        shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤ 24) := by
  intro p D_read D_upd
  have hN : p.N = 7 := motExPSC_N
  have hKc : p.K_c = 6 := motExPSC_Kc
  have hRr : p.R_r = 5 := motExPSC_Rr
  have hS : p.S = 2 := motExPSC_S
  have hL0 : p.L = 36 := motExPSC_L
  have hω : p.omega = 2 := by rw [motExPSC.omega_eq]; decide
  have hL : p.L = motExPSC.canonicalL := by decide
  have hcard : p.N + motExPSC.spec₁.R_rows ≤ Fintype.card F :=
    le_trans (by decide : p.N + motExPSC.spec₁.R_rows ≤ 15) hq
  have hRu_eq : p.N - p.omega + 1 = 6 := by rw [hω]; decide
  have hthresh : HasUpdateThreshold p F 1 6 :=
    hRu_eq ▸ psc_hasUpdateThreshold motExPSC hL hcard (by rw [hω]; decide)
  have hread_lp : minDownloadLP p D_read = 5 / 3 := by
    have hgt : p.N < D_read.card + p.omega + p.K_c := by rw [hω]; decide
    rw [minDownloadLP_eq_case2_of_lt motExPSC.hSKc motExPSC.hSRr hgt (by decide)]
    have hD₁ : (D_read.filter fun n : Fin p.N ↦ p.S ≤ n.1).card = 1 := by decide
    have hD₂ : (D_read.filter fun n : Fin p.N ↦ n.1 < p.S).card = 0 := by decide
    rw [hD₁, hD₂, hN, hKc, hRr, hS]; norm_num
  have hupd_lp : minUploadLP p D_upd 1 = 9 / 4 := by
    have hgt : p.R_r < D_upd.card + 1 + p.K_c := by decide
    have hle : D_upd.card + 1 ≤ p.omega := by rw [hω]; decide
    rw [minUploadLP_eq_case2_of_lt motExPSC.hSKc motExPSC.hSRr hgt hle]
    have hD₁ : (D_upd.filter fun n : Fin p.N ↦ p.S ≤ n.1).card = 0 := by decide
    have hD₂ : (D_upd.filter fun n : Fin p.N ↦ n.1 < p.S).card = 1 := by decide
    rw [hD₁, hD₂, hN, hKc, hRr, hS]; norm_num
  let ops : ℕ → OpSpec p := fun t ↦
    match t with
    | 0 => OpSpec.read D_read (by decide)
    | _ + 1 => OpSpec.update D_upd 1 (by rw [hω]; decide)
  obtain ⟨Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj, hopt, hsec, hunc⟩ :=
    psc_trajectory_achievability motExPSC (F := F) hL hcard ops
  refine ⟨hω, hthresh, hread_lp, hupd_lp,
    Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj,
    hopt 0, hopt 1, fun t 𝒳 h𝒳 ↦ hsec t 𝒳 (h𝒳.trans hω.symm), fun t n hn ↦ ?_, fun t n hn ↦ ?_⟩
  · have hb := (traj.state t).storageBound n hn
    have hval : (p.L : ℝ) / p.K_c = 6 := by rw [hL0, hKc]; norm_num
    exact hb.trans_eq hval
  · have hb := hunc t n hn
    have hval : (1 - (p.S : ℝ) / p.K_c) * p.L = 24 := by rw [hS, hKc, hL0]; norm_num
    exact hb.trans_eq hval

/-- **Concrete inhabitation of the Motivating Example over `𝔽₁₇`**: witnesses a concrete finite
field `F` of cardinality `17 ≥ 15` (`ZMod 17`) satisfying all operational achievability claims of
`motivating_example_achievability`. -/
theorem motivating_example_inhabited_q17 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : MeasurableSpace F)
      (_ : MeasurableSingletonClass F),
      Fintype.card F = 17 ∧
      HasUpdateThreshold motExPSC.toRDCDSParams F 1 6 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let _ : MeasurableSpace (ZMod 17) := ⊤
  let _ : MeasurableSingletonClass (ZMod 17) := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card (ZMod 17) = 17 := ZMod.card 17
  have h := motivating_example_achievability (F := ZMod 17) (by omega)
  exact ⟨ZMod 17, inferInstance, inferInstance, inferInstance, inferInstance, hcard, h.2.1⟩

/-- Homogeneous benchmark parameter tuple `(N, K_c, R_r, S, L) = (5, 2, 4, 3, 12)`. -/
def homBenchParams : HomParams :=
  ⟨⟨5, 2, 4, 3, 12, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- **Homogeneous Benchmark Achievability (`(N, R_r, K_c, S) = (5, 4, 2, 3)`, `L = 12`, `q ≥ 11`)**:
concrete non-degenerate intended-domain witness for the homogeneous regime (`K_c ≤ S`) over any
finite field `F` with `11 ≤ Fintype.card F`, certifying `Ω = 2`, the tight update threshold
`R_u = 4` at `X = 1`, exact download cost `minDownloadLP = 2` for a single dropout, exact upload
cost `minUploadLP = 2` for a single dropout at `X = 1`, and a trajectory achieving both with
uniform `L / K_c = 6` storage at all `5` servers. -/
theorem homogeneous_example_achievability {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (hq : 11 ≤ Fintype.card F) :
    let p := homBenchParams.toRDCDSParams
    let D₀ : Finset (Fin p.N) := {⟨0, Nat.zero_lt_succ 4⟩}
    p.omega = 2 ∧
    HasUpdateThreshold p F 1 4 ∧
    minDownloadLP p D₀ = 2 ∧
    minUploadLP p D₀ 1 = 2 ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
      (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
      (traj : RDCDSTrajectory.{u, u, u, u} p F Ω P Storage),
      (OpSpec.read D₀ (by decide)).matchesOptimal (traj.step 0) ∧
      (OpSpec.update D₀ 1 (by rw [homBenchParams.omega_eq]; decide)).matchesOptimal (traj.step 1) ∧
      (∀ t : ℕ, ∀ n : Fin p.N,
        shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤ 6) := by
  intro p D₀
  have hN : p.N = 5 := rfl
  have hKc : p.K_c = 2 := rfl
  have hRr : p.R_r = 4 := rfl
  have hL0 : p.L = 12 := rfl
  have hω : p.omega = 2 := by rw [homBenchParams.omega_eq]; decide
  have hL : p.L = homBenchParams.canonicalL := by decide
  have hcard : p.N + homBenchParams.specHom.R_rows ≤ Fintype.card F :=
    le_trans (by decide : p.N + homBenchParams.specHom.R_rows ≤ 11) hq
  have hRu_eq : p.N - p.omega + 1 = 4 := by rw [hω]; decide
  have hthresh : HasUpdateThreshold p F 1 4 :=
    hRu_eq ▸ hom_hasUpdateThreshold homBenchParams hL hcard (by rw [hω]; decide)
  have hread_lp : minDownloadLP p D₀ = 2 := by
    rw [minDownloadLP_eq_of_ge homBenchParams.hKcS homBenchParams.hKcRr (by decide)]
    have hD : D₀.card = 1 := by decide
    rw [hD, hN, hRr, hKc]; norm_num
  have hupd_lp : minUploadLP p D₀ 1 = 2 := by
    rw [minUploadLP_eq_of_ge homBenchParams.hKcS homBenchParams.hKcRr (by rw [hω]; decide)]
    have hD : D₀.card = 1 := by decide
    rw [hD, hN, hRr]; norm_num
  let ops : ℕ → OpSpec p := fun t ↦
    match t with
    | 0 => OpSpec.read D₀ (by decide)
    | _ + 1 => OpSpec.update D₀ 1 (by rw [hω]; decide)
  obtain ⟨Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj, hopt, _, hstor⟩ :=
    hom_trajectory_achievability homBenchParams (F := F) hL hcard ops
  refine ⟨hω, hthresh, hread_lp, hupd_lp,
    Ω, instM, P, instP, Storage, instFS, instMS, instSS, traj,
    hopt 0, hopt 1, fun t n ↦ ?_⟩
  have hb := hstor t n
  have hval : (p.L : ℝ) / p.K_c = 6 := by rw [hL0, hKc]; norm_num
  exact hb.trans_eq hval

/-- **Concrete inhabitation of the Homogeneous Benchmark over `𝔽₁₁`**: witnesses a concrete finite
field `F` of cardinality `11` (`ZMod 11`) satisfying `homogeneous_example_achievability`. -/
theorem homogeneous_example_inhabited_q11 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : MeasurableSpace F)
      (_ : MeasurableSingletonClass F),
      Fintype.card F = 11 ∧
      HasUpdateThreshold homBenchParams.toRDCDSParams F 1 4 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : MeasurableSpace (ZMod 11) := ⊤
  let _ : MeasurableSingletonClass (ZMod 11) := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have h := homogeneous_example_achievability (F := ZMod 11) (by omega)
  exact ⟨ZMod 11, inferInstance, inferInstance, inferInstance, inferInstance, hcard, h.2.1⟩

end ConcreteBenchmarks

/-! ### 4. Section V-B Source-Erratum Witnesses -/

section SectionVBErrata

/-- **Counterexample witness for unrepaired `G₁^(t)`, `G₂^(t)`, and `β'₁` when
`2 * R_r > N + S + 1`**:
1. For `unrepPSC₁` (`(N, K_c, R_r, S) = (8, 4, 7, 3)`, `Ω = 3`) in Update Case 1 (`D = ∅`, `X = 0`),
   the printed formula `max K_c (N - Ω) + 1 - R_r + |D| + X` evaluates to `-1 ≤ 0`, whereas the
   repaired active block count `pscCase1G₁ unrepPSC₁ ∅ 0` equals `1 > 0`.
2. For `unrepPSC₂` (`(N, K_c, R_r, S) = (8, 5, 7, 3)`, `Ω = 3`) in Update Case 2 (`D = {0, 1, 2}`,
   `X = 0`, `D₁ = ∅`), the printed formula `N - R_r - Ω + 1 + |D₁| + X` evaluates to `-1 ≤ 0`,
   whereas `pscCase2G₂ unrepPSC₂ D 0` equals `1 > 0`, and the repaired secondary matrix height
   `unrepPSC₂.β' 0 = 7` strictly exceeds `N - S = 5` (so the Cauchy column slice `[N - S]` is
   insufficient). -/
theorem erratum_update_G1_G2_nonpositive_witness :
    let p₁ := unrepPSC₁.toRDCDSParams
    let p₂ := unrepPSC₂.toRDCDSParams
    let D₂ : Finset (Fin p₂.N) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
    let D₂_unc := D₂.filter fun n : Fin p₂.N ↦ p₂.S ≤ n.1
    (D₂.card + 0 ≤ p₂.omega ∧ p₂.R_r < D₂.card + 0 + p₂.K_c) ∧
    (((max p₁.K_c (p₁.N - p₁.omega) : ℤ) + 1 - p₁.R_r + 0 + 0 ≤ 0) ∧
      0 < pscCase1G₁ unrepPSC₁ ∅ 0) ∧
    (((p₂.N : ℤ) - p₂.R_r - p₂.omega + 1 + D₂_unc.card + 0 ≤ 0) ∧
      0 < pscCase2G₂ unrepPSC₂ D₂ 0 ∧
      p₂.N - p₂.S < unrepPSC₂.β' ⟨0, unrepPSC₂.G₂_pos⟩) := by
  intro p₁ p₂ D₂ D₂_unc
  have hω₁ : p₁.omega = 3 := by rw [unrepPSC₁.omega_eq]; decide
  have hω₂ : p₂.omega = 3 := by rw [unrepPSC₂.omega_eq]; decide
  have hD₂ : D₂.card = 3 := by decide
  have hD₂_unc : D₂_unc.card = 0 := by decide
  refine ⟨⟨by rw [hD₂, hω₂], by rw [hD₂]; decide⟩,
    ⟨by rw [hω₁]; decide, by decide⟩,
    ⟨by rw [hω₂, hD₂_unc]; decide, by decide, by decide⟩⟩

/-- **Counterexample witness for the `PSCGen` re-encoding row index**: on the motivating example
`motExPSC` (`(N, K_c, R_r, S) = (7, 6, 5, 2)`, `G₁ = 1`, `P = 3`), the off-by-one 1-indexed formula
`R_r + G₁ - 1 + i - j` evaluates at `i = 1, j = 1` to row `5 = R_r` (inside the top `R_r` message
rows, and at `i = P = 3` only reaches row `7 < 8 = β₁`), whereas the repaired 1-indexed formula
`R_r + G₁ - j + i` (0-indexed `R_r + G₁ - 1 - j + i`) selects rows `{6, 7, 8}` required by
two-stage read decoding. -/
theorem erratum_alg2_row_index_witness :
    let p := motExPSC.toRDCDSParams
    let j₁ := (1 : ℕ)
    p.R_r + motExPSC.G₁ - 1 + 1 - j₁ = p.R_r ∧
    p.R_r + motExPSC.G₁ - 1 + motExPSC.P - j₁ < motExPSC.β ⟨0, motExPSC.G₁_pos⟩ ∧
    p.R_r + motExPSC.G₁ - j₁ + 1 = p.R_r + 1 ∧
    p.R_r + motExPSC.G₁ - j₁ + motExPSC.P = motExPSC.β ⟨0, motExPSC.G₁_pos⟩ := by
  decide

/-- **Counterexample witness for the Update Case 2 zero-padding quantifier and width**: on the
motivating example `motExPSC` (`(N, K_c, R_r, S) = (7, 6, 5, 2)`) with `D = {0}` and `X = 1`,
we have `P^(t) = 3 = P` and `G₂^(t) = 1 < 3 = G₂` (while `G₁ = 1 < G₂`). Hence the conjunction
range `i ∈ [P^(t) + 1 : P] ∧ j ∈ [G₂^(t) + 1 : G₂]` is empty even though non-active secondary
blocks `(i, j)` with `i < P^(t)` and `G₂^(t) ≤ j < G₂` exist and must be zero-padded with
secondary width `γ' j` (whereas primary block index `j = 1, 2` exceeds `G₁ = 1`). -/
theorem erratum_update_case2_zero_padding_witness :
    let p := motExPSC.toRDCDSParams
    let D : Finset (Fin p.N) := {⟨0, by decide⟩}
    pscCase2P motExPSC D 1 = motExPSC.P ∧
    pscCase2G₂ motExPSC D 1 < motExPSC.G₂ ∧
    motExPSC.G₁ < motExPSC.G₂ ∧
    (¬ ∃ i : Fin motExPSC.P, pscCase2P motExPSC D 1 ≤ i.1) ∧
    (∃ (i : Fin motExPSC.P) (j : Fin motExPSC.G₂),
      i.1 < pscCase2P motExPSC D 1 ∧ pscCase2G₂ motExPSC D 1 ≤ j.1) := by
  decide

end SectionVBErrata

end Papers.arxiv_2511_08278

end
