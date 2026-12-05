module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Papers.arxiv_2508_10650.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthomodular Track and Projection-Lattice Stabilization

Formalization of the orthomodular instantiation and stabilization proposition
from Sections 1 and 3 of Alpay and Kilictas (*The $\Phi$-Process: Operator--Algebraic Embeddings
of Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion*,
`arXiv:2508.10650`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_10650.unitaryImage`: closed subspace $V(M)$ corresponding to the
  conjugated orthogonal projection $V P V^\ast$ in the projection lattice $\mathcal{L}(H)$.
- `Papers.arxiv_2508_10650.starProjection_unitaryImage`: identification of the orthogonal
  projection onto `unitaryImage V hV M` with $V P_M V^\ast$.
- `Papers.arxiv_2508_10650.phiOml`: the orthomodular $\Phi$-operator
  $\Phi_{\mathrm{oml}}(P) = P \vee (V P V^\ast \wedge Q)$ on `ClosedSubmodule 𝕜 H`.
- `Papers.arxiv_2508_10650.isLeast_phiOml_fixedPoints`,
  `Papers.arxiv_2508_10650.phiOrderLimit_phiOml_eq_closureFixedPoint`: Knaster–Tarski
  stabilization at the least projection $P^\star \ge P_0$ satisfying
  $P^\star \ge V P^\star V^\ast \wedge Q$.
- `Papers.arxiv_2508_10650.phiOrderStage_phiOml_le_omega0_of_eq_iSup`,
  `Papers.arxiv_2508_10650.phiOrderStage_phiOml_lt_omega0_of_iterate_eq`,
  `Papers.arxiv_2508_10650.phiOrderStage_phiOml_lt_omega0_of_finiteDimensional`: stage-$\omega$
  and finite-dimensional ordinal stage bounds.
- `Papers.arxiv_2508_10650.omlNoncommutingWitness`: concrete non-commuting three-dimensional
  witness on `EuclideanSpace ℝ (Fin 3)` stabilizing strictly in two steps.

## Source correspondence

- `\label{para:oml}` and Section 3 (`Orthomodular track: example and proof`): `unitaryImage`,
  `unitaryImage_def`, `mem_unitaryImage_iff`, `mem_unitaryImage_iff_star_mem`,
  `starProjection_unitaryImage`, `monotone_unitaryImage`, `phiOml`, `phiOml_def`,
  `monotone_phiOml`, `le_phiOml`, `isInflationaryOperator_phiOml`,
  `phiOrderLimit_phiOml_eq_closureFixedPoint`, `isLeast_phiOml_fixedPoints`,
  `phiOrderStage_phiOml_le_omega0_of_eq_iSup`, `phiOrderStage_phiOml_lt_omega0_of_iterate_eq`,
  `phiOrderStage_phiOml_lt_omega0_of_finiteDimensional`, `omlNoncommutingWitness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section OrthomodularTrack

open Order
open scoped InnerProductSpace

section GeneralHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Forward image of a closed subspace `M : ClosedSubmodule 𝕜 H` under a unitary operator `V`,
modeling the projection conjugation $P \mapsto V P V^\ast$ in the projection lattice
$\mathcal{L}(H)$. -/
def unitaryImage (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H)) (M : ClosedSubmodule 𝕜 H) :
    ClosedSubmodule 𝕜 H where
  toSubmodule := (M : Submodule 𝕜 H).map V.toLinearMap
  isClosed' := by
    have heq : (((M : Submodule 𝕜 H).map V.toLinearMap : Submodule 𝕜 H) : Set H) =
        (fun y : H ↦ star V y) ⁻¹' (M : Set H) := by
      ext y
      simp only [SetLike.mem_coe, Submodule.mem_map, ContinuousLinearMap.coe_coe,
        Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmul : star V (V x) = x := by
          have h := congrArg (fun T : H →L[𝕜] H ↦ T x) (Unitary.star_mul_self_of_mem hV)
          simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
        rwa [hmul]
      · intro hy
        refine ⟨star V y, hy, ?_⟩
        have h := congrArg (fun T : H →L[𝕜] H ↦ T y) (Unitary.mul_star_self_of_mem hV)
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
    change IsClosed (((M : Submodule 𝕜 H).map V.toLinearMap : Submodule 𝕜 H) : Set H)
    rw [heq]
    exact M.isClosed'.preimage (star V).continuous

/-- Definitional unfolding of the underlying submodule of `unitaryImage`. -/
theorem unitaryImage_def (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (M : ClosedSubmodule 𝕜 H) :
    (unitaryImage V hV M).toSubmodule = (M : Submodule 𝕜 H).map V.toLinearMap :=
  rfl

/-- Membership characterization for `unitaryImage V hV M`. -/
@[simp, grind =]
theorem mem_unitaryImage_iff (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (M : ClosedSubmodule 𝕜 H) (y : H) :
    y ∈ unitaryImage V hV M ↔ ∃ x ∈ M, V x = y :=
  Iff.rfl

/-- Adjoint membership characterization for `unitaryImage V hV M`. -/
theorem mem_unitaryImage_iff_star_mem (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (M : ClosedSubmodule 𝕜 H) (y : H) :
    y ∈ unitaryImage V hV M ↔ star V y ∈ M := by
  rw [mem_unitaryImage_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmul : star V (V x) = x := by
      have h := congrArg (fun T : H →L[𝕜] H ↦ T x) (Unitary.star_mul_self_of_mem hV)
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
    rwa [hmul]
  · intro hy
    refine ⟨star V y, hy, ?_⟩
    have h := congrArg (fun T : H →L[𝕜] H ↦ T y) (Unitary.mul_star_self_of_mem hV)
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h

/-- The orthogonal projection onto `unitaryImage V hV M` is $V P_M V^\ast$. -/
theorem starProjection_unitaryImage (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (M : ClosedSubmodule 𝕜 H) :
    (unitaryImage V hV M).toSubmodule.starProjection =
      V * M.toSubmodule.starProjection * star V := by
  ext y
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (K := (unitaryImage V hV M).toSubmodule) ?_ ?_
  · refine ⟨M.toSubmodule.starProjection (star V y),
      M.toSubmodule.starProjection_apply_mem _, ?_⟩
    rfl
  · rw [Submodule.mem_orthogonal']
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    have hVy : V (star V y) = y := by
      have h := congrArg (fun T : H →L[𝕜] H ↦ T y) (Unitary.mul_star_self_of_mem hV)
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
    have hinner : ⟪V (star V y - M.toSubmodule.starProjection (star V y)), V x⟫_𝕜 =
        ⟪star V y - M.toSubmodule.starProjection (star V y), x⟫_𝕜 :=
      ContinuousLinearMap.inner_map_map_of_mem_unitary hV _ _
    have hdiff : y - (V * M.toSubmodule.starProjection * star V) y =
        V (star V y - M.toSubmodule.starProjection (star V y)) := by
      change y - V (M.toSubmodule.starProjection (star V y)) = _
      rw [map_sub, hVy]
    have horth : ⟪star V y - M.toSubmodule.starProjection (star V y), x⟫_𝕜 = 0 :=
      (M.toSubmodule.mem_orthogonal' _).mp (M.toSubmodule.sub_starProjection_mem_orthogonal _) x hx
    rw [hdiff]
    calc ⟪V (star V y - M.toSubmodule.starProjection (star V y)), V x⟫_𝕜
        = ⟪star V y - M.toSubmodule.starProjection (star V y), x⟫_𝕜 := hinner
      _ = 0 := horth

/-- `unitaryImage V hV` is monotone on `ClosedSubmodule 𝕜 H`. -/
theorem monotone_unitaryImage (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H)) :
    Monotone (unitaryImage V hV) := by
  intro A B hAB y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, hAB hx, rfl⟩

/-- Orthomodular $\Phi$-operator $\Phi_{\mathrm{oml}}(P) := P \vee (V P V^\ast \wedge Q)$ on the
complete orthomodular lattice `ClosedSubmodule 𝕜 H`. -/
def phiOml (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H)) (Q P : ClosedSubmodule 𝕜 H) :
    ClosedSubmodule 𝕜 H :=
  P ⊔ (unitaryImage V hV P ⊓ Q)

/-- Definitional unfolding of `phiOml`. -/
theorem phiOml_def (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H)) (Q P : ClosedSubmodule 𝕜 H) :
    phiOml V hV Q P = P ⊔ (unitaryImage V hV P ⊓ Q) :=
  rfl

/-- `phiOml V hV Q` is monotone on `ClosedSubmodule 𝕜 H`. -/
theorem monotone_phiOml (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (Q : ClosedSubmodule 𝕜 H) : Monotone (phiOml V hV Q) :=
  fun _ _ hAB ↦ sup_le_sup hAB (inf_le_inf_right Q (monotone_unitaryImage V hV hAB))

/-- `phiOml V hV Q` is inflationary: $P \le \Phi_{\mathrm{oml}}(P)$ for all $P$. -/
theorem le_phiOml (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (Q P : ClosedSubmodule 𝕜 H) : P ≤ phiOml V hV Q P :=
  le_sup_left

/-- Bundled inflationary-operator instance for `phiOml V hV Q`. -/
theorem isInflationaryOperator_phiOml (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (Q : ClosedSubmodule 𝕜 H) : IsInflationaryOperator (phiOml V hV Q) :=
  ⟨monotone_phiOml V hV Q, le_phiOml V hV Q⟩

/-- Identification of `phiOrderLimit (phiOml V hV Q) P₀` with the Knaster–Tarski closure fixed
point `Order.closureFixedPoint (phiOml V hV Q) P₀`. -/
theorem phiOrderLimit_phiOml_eq_closureFixedPoint (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (Q P₀ : ClosedSubmodule 𝕜 H) :
    phiOrderLimit (phiOml V hV Q) P₀ = closureFixedPoint (phiOml V hV Q) P₀ :=
  phiOrderLimit_eq_closureFixedPoint (monotone_phiOml V hV Q) (le_phiOml V hV Q P₀)

/-- Orthomodular stabilization theorem: transfinite iteration of `phiOml V hV Q` starting from
`P₀` stabilizes at the least closed subspace $P^\star \in \mathcal{L}(H)$ satisfying
$P_0 \le P^\star$ and $V P^\star V^\ast \wedge Q \le P^\star$. -/
theorem isLeast_phiOml_fixedPoints (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (Q P₀ : ClosedSubmodule 𝕜 H) :
    IsLeast {P : ClosedSubmodule 𝕜 H | P₀ ≤ P ∧ unitaryImage V hV P ⊓ Q ≤ P}
      (phiOrderLimit (phiOml V hV Q) P₀) := by
  have hmono := monotone_phiOml V hV Q
  have hle := le_phiOml V hV Q P₀
  refine ⟨⟨?_, ?_⟩, fun P hP ↦ ?_⟩
  · rw [phiOrderLimit_def]
    nth_rw 1 [← ordinalOrderIter_zero (phiOml V hV Q) P₀]
    exact ordinalOrderIter_mono_of_le_apply hmono hle zero_le
  · have hfix := map_phiOrderLimit hmono hle
    exact le_sup_right.trans hfix.le
  · rw [phiOrderLimit_def]
    exact ordinalOrderIter_le_of_prefixed hmono hP.1 (sup_le le_rfl hP.2)
      (phiOrderStage (phiOml V hV Q) P₀)

/-- Whenever the countable supremum $\bigvee_{n \in \mathbb{N}} \Phi_{\mathrm{oml}}^n(P_0)$
is already fixed by `phiOml V hV Q`, stabilization occurs at ordinal stage at most $\omega$. -/
theorem phiOrderStage_phiOml_le_omega0_of_eq_iSup (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H))
    (Q P₀ : ClosedSubmodule 𝕜 H)
    (hfix : phiOml V hV Q (⨆ n : ℕ, (phiOml V hV Q)^[n] P₀) =
      ⨆ n : ℕ, (phiOml V hV Q)^[n] P₀) :
    phiOrderStage (phiOml V hV Q) P₀ ≤ Ordinal.omega0 ∧
      phiOrderLimit (phiOml V hV Q) P₀ = ⨆ n : ℕ, (phiOml V hV Q)^[n] P₀ := by
  have hstage : phiOrderStage (phiOml V hV Q) P₀ ≤ Ordinal.omega0 := by
    refine csInf_le (OrderBot.bddBelow _) ?_
    change ordinalOrderIter (phiOml V hV Q) P₀ Ordinal.omega0 =
      ordinalOrderIter (phiOml V hV Q) P₀ (Ordinal.omega0 + 1)
    rw [ordinalOrderIter_add_one, ordinalOrderIter_omega0, hfix]
  refine ⟨hstage, ?_⟩
  rw [← ordinalOrderIter_omega0]
  exact (ordinalOrderIter_eq_phiOrderLimit_of_le (monotone_phiOml V hV Q) (le_phiOml V hV Q P₀)
    hstage).symm

/-- If `(phiOml V hV Q)^[N + 1] P₀ = (phiOml V hV Q)^[N] P₀`, then stabilization occurs by
finite stage $N < \omega$ and `phiOrderLimit (phiOml V hV Q) P₀ = (phiOml V hV Q)^[N] P₀`. -/
theorem phiOrderStage_phiOml_lt_omega0_of_iterate_eq (V : H →L[𝕜] H)
    (hV : V ∈ unitary (H →L[𝕜] H)) (Q P₀ : ClosedSubmodule 𝕜 H) {N : ℕ}
    (hN : (phiOml V hV Q)^[N + 1] P₀ = (phiOml V hV Q)^[N] P₀) :
    phiOrderStage (phiOml V hV Q) P₀ ≤ (N : Ordinal) ∧
      phiOrderStage (phiOml V hV Q) P₀ < Ordinal.omega0 ∧
      phiOrderLimit (phiOml V hV Q) P₀ = (phiOml V hV Q)^[N] P₀ := by
  have hstage : phiOrderStage (phiOml V hV Q) P₀ ≤ (N : Ordinal) := by
    refine csInf_le (OrderBot.bddBelow _) ?_
    change ordinalOrderIter (phiOml V hV Q) P₀ (N : Ordinal) =
      ordinalOrderIter (phiOml V hV Q) P₀ ((N : Ordinal) + 1)
    rw [ordinalOrderIter_add_one, ordinalOrderIter_natCast,
      ← Function.iterate_succ_apply' (phiOml V hV Q) N P₀, hN]
  refine ⟨hstage, lt_of_le_of_lt hstage (Ordinal.natCast_lt_omega0 N), ?_⟩
  rw [← ordinalOrderIter_natCast (phiOml V hV Q) P₀ N]
  exact (ordinalOrderIter_eq_phiOrderLimit_of_le (monotone_phiOml V hV Q) (le_phiOml V hV Q P₀)
    hstage).symm

/-- On a finite-dimensional Hilbert space, the ascending chain of subspaces stabilizes in at most
`Module.finrank 𝕜 H` finite steps, so `phiOrderStage (phiOml V hV Q) P₀ < ω`. -/
theorem phiOrderStage_phiOml_lt_omega0_of_finiteDimensional [FiniteDimensional 𝕜 H]
    (V : H →L[𝕜] H) (hV : V ∈ unitary (H →L[𝕜] H)) (Q P₀ : ClosedSubmodule 𝕜 H) :
    phiOrderStage (phiOml V hV Q) P₀ ≤ (Module.finrank 𝕜 H : Ordinal) ∧
      phiOrderStage (phiOml V hV Q) P₀ < Ordinal.omega0 := by
  have hmono := monotone_phiOml V hV Q
  have hle := le_phiOml V hV Q P₀
  let seq : ℕ → ClosedSubmodule 𝕜 H := fun n ↦ (phiOml V hV Q)^[n] P₀
  have hseq_mono : Monotone seq := fun m n hmn ↦ by
    simpa only [seq, ordinalOrderIter_natCast] using
      ordinalOrderIter_mono_of_le_apply hmono hle (Nat.cast_le.mpr hmn)
  have hex : ∃ N ≤ Module.finrank 𝕜 H, seq (N + 1) = seq N := by
    by_contra hnot
    push Not at hnot
    have hlt_seq : ∀ k ≤ Module.finrank 𝕜 H, seq k < seq (k + 1) := fun k hk ↦
      lt_of_le_of_ne (hseq_mono (Nat.le_succ k)) (hnot k hk).symm
    have hsub_lt : ∀ k ≤ Module.finrank 𝕜 H,
        (seq k).toSubmodule < (seq (k + 1)).toSubmodule := fun k hk ↦
      lt_of_le_of_ne (hlt_seq k hk).le fun h ↦
        (hlt_seq k hk).ne (ClosedSubmodule.toSubmodule_injective h)
    have hrank_step : ∀ k ≤ Module.finrank 𝕜 H,
        Module.finrank 𝕜 (seq k).toSubmodule <
          Module.finrank 𝕜 (seq (k + 1)).toSubmodule := fun k hk ↦
      Submodule.finrank_strictMono (hsub_lt k hk)
    have hcard : ∀ k ≤ Module.finrank 𝕜 H + 1,
        k ≤ Module.finrank 𝕜 (seq k).toSubmodule := fun k hk ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk_le : k ≤ Module.finrank 𝕜 H := by omega
        have hstep := hrank_step k hk_le
        have ihk := ih (by omega)
        omega
    have htop := hcard (Module.finrank 𝕜 H + 1) le_rfl
    have hle_top : Module.finrank 𝕜 (seq (Module.finrank 𝕜 H + 1)).toSubmodule ≤
        Module.finrank 𝕜 H := Submodule.finrank_le _
    omega
  obtain ⟨N, hNle, hNeq⟩ := hex
  have hres := phiOrderStage_phiOml_lt_omega0_of_iterate_eq V hV Q P₀ hNeq
  exact ⟨hres.1.trans (Nat.cast_le.mpr hNle), hres.2.1⟩

end GeneralHilbert

section OrthomodularWitness

open scoped InnerProductSpace

private noncomputable def omlRotMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 1 => 3 / 5
    | 0, 2 => -(4 / 5)
    | 1, 0 => 1
    | 2, 1 => 4 / 5
    | 2, 2 => 3 / 5
    | _, _ => 0

private lemma omlRotMat_mem_unitaryGroup : omlRotMat ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Fin.sum_univ_three,
    Matrix.one_apply, omlRotMat, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private noncomputable def omlRotCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) omlRotMat

private lemma omlRotCLM_mem_unitary :
    omlRotCLM ∈ unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) omlRotMat_mem_unitaryGroup

private lemma omlRotCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    omlRotCLM x =
      !₂[(3 / 5) * x 1 - (4 / 5) * x 2, x 0, (4 / 5) * x 1 + (3 / 5) * x 2] := by
  ext i
  rw [omlRotCLM, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  fin_cases i
  · simp [omlRotMat]; ring
  · simp [omlRotMat]
  · simp [omlRotMat]

private def closedSubmoduleSpan (S : Set (EuclideanSpace ℝ (Fin 3))) :
    ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  toSubmodule := Submodule.span ℝ S
  isClosed' := (Submodule.span ℝ S).isClosed_of_finiteDimensional

private lemma mem_closedSubmoduleSpan_iff {S : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ closedSubmoduleSpan S ↔ x ∈ Submodule.span ℝ S :=
  Iff.rfl

private noncomputable def omlP0 : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  closedSubmoduleSpan {!₂[(1 : ℝ), 0, 0]}

private noncomputable def omlQ : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  closedSubmoduleSpan {!₂[(0 : ℝ), 1, 0], !₂[3 / 5, 0, 4 / 5]}

private lemma omlP0_inf_omlQ : omlP0 ⊓ omlQ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hx0, hxQ⟩
  change x ∈ Submodule.span ℝ {!₂[(1 : ℝ), 0, 0]} at hx0
  change x ∈ Submodule.span ℝ {!₂[(0 : ℝ), 1, 0], !₂[3 / 5, 0, 4 / 5]} at hxQ
  rw [Submodule.mem_span_singleton] at hx0
  rw [Submodule.mem_span_pair] at hxQ
  rcases hx0 with ⟨a, rfl⟩
  rcases hxQ with ⟨b, c, hbc⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hbc
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hbc
  have ha : a = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hbc
    norm_num at h1 h2 h0
    linarith
  simp [ha]

private lemma omlP0_inf_omlQ_compl : omlP0 ⊓ omlQᶜ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hx0, hxQc⟩
  change x ∈ Submodule.span ℝ {!₂[(1 : ℝ), 0, 0]} at hx0
  rw [Submodule.mem_span_singleton] at hx0
  rcases hx0 with ⟨a, rfl⟩
  have horth : ⟪!₂[(3 / 5 : ℝ), 0, 4 / 5], a • !₂[(1 : ℝ), 0, 0]⟫_ℝ = 0 := by
    exact (ClosedSubmodule.mem_compl_iff.mp hxQc) !₂[3 / 5, 0, 4 / 5]
      (Submodule.subset_span (by simp))
  rw [PiLp.inner_apply, Fin.sum_univ_three] at horth
  norm_num at horth
  simp [horth]

private lemma not_commutes_omlP0_omlQ : ¬ Ortholattice.Commutes omlP0 omlQ := by
  intro hcomm
  rw [Ortholattice.commutes_iff, omlP0_inf_omlQ, omlP0_inf_omlQ_compl, sup_bot_eq] at hcomm
  have hmem : !₂[(1 : ℝ), 0, 0] ∈ omlP0 := Submodule.subset_span (by simp)
  rw [hcomm, ClosedSubmodule.mem_bot] at hmem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hmem
  norm_num at h0

private lemma phiOml_step1 :
    phiOml omlRotCLM omlRotCLM_mem_unitary omlQ omlP0 =
      closedSubmoduleSpan {!₂[(1 : ℝ), 0, 0], !₂[0, 1, 0]} := by
  let P1 := closedSubmoduleSpan {!₂[(1 : ℝ), 0, 0], !₂[0, 1, 0]}
  have hsub : unitaryImage omlRotCLM omlRotCLM_mem_unitary omlP0 ≤ omlQ := by
    rintro y ⟨x, hx, rfl⟩
    change x ∈ Submodule.span ℝ {!₂[(1 : ℝ), 0, 0]} at hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    have heq : omlRotCLM (a • !₂[(1 : ℝ), 0, 0]) = a • !₂[(0 : ℝ), 1, 0] := by
      ext i
      rw [omlRotCLM_apply]
      fin_cases i <;> simp
    have hmem : omlRotCLM (a • !₂[(1 : ℝ), 0, 0]) ∈ omlQ := by
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    exact hmem
  rw [phiOml_def, inf_of_le_left hsub]
  refine le_antisymm (sup_le ?_ ?_) (Submodule.span_le.mpr ?_)
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (by simp)))
  · rintro y ⟨x, hx, rfl⟩
    change x ∈ Submodule.span ℝ {!₂[(1 : ℝ), 0, 0]} at hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    have heq : omlRotCLM (a • !₂[(1 : ℝ), 0, 0]) = a • !₂[(0 : ℝ), 1, 0] := by
      ext i
      rw [omlRotCLM_apply]
      fin_cases i <;> simp
    have hmem : omlRotCLM (a • !₂[(1 : ℝ), 0, 0]) ∈ P1 := by
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    exact hmem
  · intro z hz
    rcases hz with rfl | rfl
    · exact (le_sup_left : omlP0 ≤ omlP0 ⊔ unitaryImage omlRotCLM omlRotCLM_mem_unitary omlP0)
        (Submodule.subset_span (by simp))
    · refine (le_sup_right :
        unitaryImage omlRotCLM omlRotCLM_mem_unitary omlP0 ≤
          omlP0 ⊔ unitaryImage omlRotCLM omlRotCLM_mem_unitary omlP0)
        ⟨!₂[(1 : ℝ), 0, 0], Submodule.subset_span (by simp), ?_⟩
      ext i
      change omlRotCLM !₂[(1 : ℝ), 0, 0] i = !₂[(0 : ℝ), 1, 0] i
      rw [omlRotCLM_apply]
      fin_cases i <;> simp

private lemma phiOml_step2 :
    (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ)^[2] omlP0 = ⊤ := by
  rw [Function.iterate_succ_apply', Function.iterate_one, phiOml_step1, phiOml_def]
  let P1 := closedSubmoduleSpan {!₂[(1 : ℝ), 0, 0], !₂[0, 1, 0]}
  have hvec1 : !₂[(3 / 5 : ℝ), 0, 4 / 5] ∈
      unitaryImage omlRotCLM omlRotCLM_mem_unitary P1 ⊓ omlQ := by
    refine ⟨⟨!₂[(0 : ℝ), 1, 0], Submodule.subset_span (by simp), ?_⟩,
      Submodule.subset_span (by simp)⟩
    ext i
    change omlRotCLM !₂[(0 : ℝ), 1, 0] i = !₂[(3 / 5 : ℝ), 0, 4 / 5] i
    rw [omlRotCLM_apply]
    fin_cases i <;> simp
  have hvec0 : !₂[(1 : ℝ), 0, 0] ∈ P1 := Submodule.subset_span (by simp)
  have he2 : !₂[(0 : ℝ), 0, 1] ∈
      P1 ⊔ (unitaryImage omlRotCLM omlRotCLM_mem_unitary P1 ⊓ omlQ) := by
    have hsum : !₂[(0 : ℝ), 0, 1] =
        (5 / 4 : ℝ) • !₂[(3 / 5 : ℝ), 0, 4 / 5] - (3 / 4 : ℝ) • !₂[(1 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> norm_num
    rw [hsum]
    have hL : P1 ≤ P1 ⊔ (unitaryImage omlRotCLM omlRotCLM_mem_unitary P1 ⊓ omlQ) := le_sup_left
    have hR : unitaryImage omlRotCLM omlRotCLM_mem_unitary P1 ⊓ omlQ ≤
        P1 ⊔ (unitaryImage omlRotCLM omlRotCLM_mem_unitary P1 ⊓ omlQ) := le_sup_right
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hR hvec1))
      (Submodule.smul_mem _ _ (hL hvec0))
  rw [eq_top_iff]
  intro x _
  have hdecomp : x = x 0 • !₂[(1 : ℝ), 0, 0] + x 1 • !₂[(0 : ℝ), 1, 0] +
      x 2 • !₂[(0 : ℝ), 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hdecomp]
  have hL : P1 ≤ P1 ⊔ (unitaryImage omlRotCLM omlRotCLM_mem_unitary P1 ⊓ omlQ) := le_sup_left
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hL (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (hL (Submodule.subset_span (by simp)))))
    (Submodule.smul_mem _ _ he2)

/-- Concrete non-commuting orthomodular witness on `EuclideanSpace ℝ (Fin 3)`: starting from
$P_0 = \mathrm{span}\{e_0\}$, with non-commuting $Q = \mathrm{span}\{e_1, \tfrac{3}{5}e_0 +
\tfrac{4}{5}e_2\}$ and unitary rotation $V$, the chain strictly ascends
$P_0 < P_1 < P_2 = \top$ and stabilizes at exact ordinal stage $2 < \omega$. -/
theorem omlNoncommutingWitness :
    ∃ (V : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (hV : V ∈ unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
      (Q P₀ : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 3))),
      ¬ Ortholattice.Commutes P₀ Q ∧
      P₀ < phiOml V hV Q P₀ ∧
      phiOml V hV Q P₀ < (phiOml V hV Q)^[2] P₀ ∧
      phiOrderStage (phiOml V hV Q) P₀ = 2 ∧
      phiOrderLimit (phiOml V hV Q) P₀ = ⊤ := by
  have h1_lt : omlP0 < phiOml omlRotCLM omlRotCLM_mem_unitary omlQ omlP0 := by
    refine lt_of_le_of_ne (le_phiOml _ _ _ _) fun heq ↦ ?_
    have he1 : !₂[(0 : ℝ), 1, 0] ∈ phiOml omlRotCLM omlRotCLM_mem_unitary omlQ omlP0 := by
      rw [phiOml_step1]
      exact Submodule.subset_span (by simp)
    rw [← heq, omlP0, mem_closedSubmoduleSpan_iff, Submodule.mem_span_singleton] at he1
    rcases he1 with ⟨a, ha⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ha
    norm_num at h1
  have h2_lt : phiOml omlRotCLM omlRotCLM_mem_unitary omlQ omlP0 <
      (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ)^[2] omlP0 := by
    rw [phiOml_step2]
    refine lt_top_iff_ne_top.mpr fun heq ↦ ?_
    have he2 : !₂[(0 : ℝ), 0, 1] ∈ phiOml omlRotCLM omlRotCLM_mem_unitary omlQ omlP0 := by
      rw [heq]; trivial
    rw [phiOml_step1, mem_closedSubmoduleSpan_iff, Submodule.mem_span_pair] at he2
    rcases he2 with ⟨a, b, hab⟩
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hab
    norm_num at h2
  have h3_eq : (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ)^[3] omlP0 =
      (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ)^[2] omlP0 := by
    rw [Function.iterate_succ_apply', phiOml_step2, phiOml_def]
    exact top_sup_eq _
  have hstage_le : phiOrderStage (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ) omlP0 ≤ 2 := by
    simpa only [Nat.cast_ofNat] using
      (phiOrderStage_phiOml_lt_omega0_of_iterate_eq omlRotCLM omlRotCLM_mem_unitary omlQ omlP0
        h3_eq).1
  have hstage_ge : (2 : Ordinal) ≤
      phiOrderStage (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ) omlP0 := by
    by_contra hlt
    push Not at hlt
    have hlt_om : phiOrderStage (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ) omlP0 <
        Ordinal.omega0 := by
      refine hlt.trans ?_
      simpa only [Nat.cast_ofNat] using Ordinal.natCast_lt_omega0 2
    obtain ⟨k, hcast⟩ := Ordinal.lt_omega0.mp hlt_om
    have hk2 : k < 2 := by
      rw [hcast] at hlt
      exact_mod_cast hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    have hfix := ordinalOrderIter_phiOrderStage_eq_add_one
      (monotone_phiOml omlRotCLM omlRotCLM_mem_unitary omlQ)
      (le_phiOml omlRotCLM omlRotCLM_mem_unitary omlQ omlP0)
    rw [hcast] at hfix
    rcases hk01 with rfl | rfl
    · rw [Nat.cast_zero, zero_add, ordinalOrderIter_zero, ← Nat.cast_one,
        ordinalOrderIter_natCast, Function.iterate_one] at hfix
      exact h1_lt.ne hfix
    · have hfix' : phiOml omlRotCLM omlRotCLM_mem_unitary omlQ omlP0 =
          (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ)^[2] omlP0 := by
        simpa only [ordinalOrderIter_add_one, ordinalOrderIter_natCast,
          Function.iterate_one, Function.iterate_succ_apply',
          Function.iterate_zero_apply] using hfix
      exact h2_lt.ne hfix'
  have hlimit : phiOrderLimit (phiOml omlRotCLM omlRotCLM_mem_unitary omlQ) omlP0 = ⊤ := by
    have h := (phiOrderStage_phiOml_lt_omega0_of_iterate_eq omlRotCLM omlRotCLM_mem_unitary
      omlQ omlP0 h3_eq).2.2
    rwa [phiOml_step2] at h
  exact ⟨omlRotCLM, omlRotCLM_mem_unitary, omlQ, omlP0, not_commutes_omlP0_omlQ, h1_lt, h2_lt,
    le_antisymm hstage_le hstage_ge, hlimit⟩

end OrthomodularWitness

end OrthomodularTrack

end Papers.arxiv_2508_10650
