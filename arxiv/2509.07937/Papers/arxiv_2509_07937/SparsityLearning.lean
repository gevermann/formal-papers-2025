module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07937.SupportLearning
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Hamiltonian Learning (`Section 4`: Algorithm 5 and Theorem 4)

This module formalizes Algorithm 5 (`alg:intol_sparse_learn`) and Theorem 4 (`thm:intol_learn`)
of S. D. Sinha and Y. Tong, *Improved Hamiltonian learning and sparsity testing through Bell
sampling* (`arXiv:2509.07937`, `main.tex:430-435, 513-563`), proved completely from first
principles under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2509_07937.learnCoeffListPMF`: sequential invocation of Algorithm 4
  (`coeffLearnPMF`) over a list of candidate Pauli operators with `ε / 2` thresholding.
* `Papers.arxiv_2509_07937.keepTopM`: deterministic `M`-sparse truncation preserving
  `[-1, 1]`-boundedness and leaving already-`M`-sparse coefficient maps unchanged.
* `Papers.arxiv_2509_07937.sparseLearnPMF`, `sparseLearnTotalTime`: Algorithm 5
  (`alg:intol_sparse_learn`), hierarchical sparse Hamiltonian learner combining Algorithms 3 & 4.

## Main results

* `Papers.arxiv_2509_07937.sparseLearnPMF_support_props`: every supported output of Algorithm 5
  is unconditionally Hermitian, traceless, `M`-sparse, with all Pauli coefficients in `[-1, 1]`.
* `Papers.arxiv_2509_07937.sparseLearnTotalTime_le`: explicit `O((M / ε) log³(8 M / (ε δ)))`
  total evolution time bound.
* `Papers.arxiv_2509_07937.thm_intol_learn`: Theorem 4 (`thm:intol_learn`, `main.tex:430-435`),
  `ℓ∞`-accurate `M`-sparse learning with probability `≥ 1 - δ` and total evolution time
  `O~(M / ε)`.
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set

/-! ### Sequential coefficient learning and `M`-sparse truncation -/

/-- Sequential invocation of Algorithm 4 (`coeffLearnPMF`) over a list of candidate Pauli
indices, thresholding small estimates `|val| ≤ ε / 2` to `0` to prevent false positives. -/
noncomputable def learnCoeffListPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (M : ℕ) (ε δ : ℝ) (c : PauliIdx n → ℝ) : List (PauliIdx n) → PMF (PauliIdx n → ℝ)
  | [] => PMF.pure c
  | s :: rest =>
      if hs : s = 0 then
        learnCoeffListPMF H hH M ε δ c rest
      else
        (coeffLearnPMF H hH hs M (ε / 2) δ).bind fun val ↦
          let v := if |val| ≤ ε / 2 then (0 : ℝ) else val
          learnCoeffListPMF H hH M ε δ (Function.update c s v) rest

/-- Unconditional support invariant for `learnCoeffListPMF`: `c' 0 = 0` and `∀ x, |c' x| ≤ 1`. -/
private theorem learnCoeffListPMF_support_props {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (M : ℕ) (ε δ : ℝ) :
    ∀ (ls : List (PauliIdx n)) (c : PauliIdx n → ℝ),
      c 0 = 0 → (∀ x, |c x| ≤ 1) →
      ∀ c' ∈ (learnCoeffListPMF H hH M ε δ c ls).support,
        c' 0 = 0 ∧ ∀ x, |c' x| ≤ 1 := by
  intro ls
  induction ls with
  | nil =>
    intro c hc0 hcb c' hc'
    simp only [learnCoeffListPMF, PMF.support_pure, Set.mem_singleton_iff] at hc'
    subst hc'; exact ⟨hc0, hcb⟩
  | cons s rest ih =>
    intro c hc0 hcb c' hc'
    rw [learnCoeffListPMF] at hc'
    split_ifs at hc' with hs
    · exact ih c hc0 hcb c' hc'
    · rw [PMF.mem_support_bind_iff] at hc'
      obtain ⟨val, hval, hc'rest⟩ := hc'
      have hval_Icc := coeffLearnPMF_support_mem_Icc H hH hs M (ε / 2) δ hval
      have hv_le : |if |val| ≤ ε / 2 then (0 : ℝ) else val| ≤ 1 := by
        split_ifs
        · norm_num
        · exact abs_le.mpr hval_Icc
      refine ih (Function.update c s (if |val| ≤ ε / 2 then (0 : ℝ) else val)) ?_ ?_ c' hc'rest
      · rw [Function.update_of_ne (Ne.symm hs)]; exact hc0
      · intro x
        by_cases hxs : x = s
        · subst hxs; simpa using hv_le
        · rw [Function.update_of_ne hxs]; exact hcb x

/-- Good-state predicate maintained across rounds of Algorithm 5: `c 0 = 0`, all coefficients
in `[-1, 1]`, and every nonzero entry belongs to `pauliSupport H` and is `ε`-accurate. -/
private def GoodCoeffState {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ε : ℝ) (c : PauliIdx n → ℝ) : Prop :=
  c 0 = 0 ∧ (∀ x, |c x| ≤ 1) ∧
    ∀ x : PauliIdx n, c x ≠ 0 → x ∈ pauliSupport H ∧ |c x - (pauliCoeff H x).re| ≤ ε

/-- Correctness of `learnCoeffListPMF` by list induction: failure probability is at most
`ls.length * δ`, preserving `GoodCoeffState` and ensuring every already-accurate index as well
as every nonzero index in `ls` is learned within `ε`. -/
private theorem learnCoeffListPMF_correct {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {M : ℕ} (hspec : specNorm H ≤ (M : ℝ))
    (hHcoeff : ∀ x : PauliIdx n, ‖pauliCoeff H x‖ ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∀ (ls : List (PauliIdx n)) (c : PauliIdx n → ℝ),
      GoodCoeffState H ε c →
      ((learnCoeffListPMF H hH M ε δ c ls).toOuterMeasure
        {c' | ¬ (GoodCoeffState H ε c' ∧
          (∀ x, |c x - (pauliCoeff H x).re| ≤ ε → |c' x - (pauliCoeff H x).re| ≤ ε) ∧
          (∀ x ∈ ls, x ≠ 0 → |c' x - (pauliCoeff H x).re| ≤ ε))}).toReal ≤
        (ls.length : ℝ) * δ := by
  intro ls
  induction ls with
  | nil =>
    intro c hc
    simp only [learnCoeffListPMF, List.length_nil, Nat.cast_zero, zero_mul]
    have hnot : c ∉ {c' | ¬ (GoodCoeffState H ε c' ∧
        (∀ x, |c x - (pauliCoeff H x).re| ≤ ε → |c' x - (pauliCoeff H x).re| ≤ ε) ∧
        (∀ x ∈ ([] : List (PauliIdx n)), x ≠ 0 → |c' x - (pauliCoeff H x).re| ≤ ε))} := by
      simp only [Set.mem_ofPred_eq, not_not]
      exact ⟨hc, fun _ h ↦ h, fun _ hx ↦ by simp at hx⟩
    simp only [PMF.toOuterMeasure_pure_apply, hnot, ↓reduceIte, ENNReal.toReal_zero, le_refl]
  | cons s rest ih =>
    intro c hc
    rw [learnCoeffListPMF]
    split_ifs with hs
    · subst hs
      have hih := ih c hc
      have hsub :
          {c' | ¬ (GoodCoeffState H ε c' ∧
            (∀ x, |c x - (pauliCoeff H x).re| ≤ ε → |c' x - (pauliCoeff H x).re| ≤ ε) ∧
            (∀ x ∈ (0 : PauliIdx n) :: rest, x ≠ 0 → |c' x - (pauliCoeff H x).re| ≤ ε))} ⊆
          {c' | ¬ (GoodCoeffState H ε c' ∧
            (∀ x, |c x - (pauliCoeff H x).re| ≤ ε → |c' x - (pauliCoeff H x).re| ≤ ε) ∧
            (∀ x ∈ rest, x ≠ 0 → |c' x - (pauliCoeff H x).re| ≤ ε))} := by
        intro c' hc' hgood
        apply hc'
        refine ⟨hgood.1, hgood.2.1, fun x hx hx0 ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hx0
        · exact hgood.2.2 x hmem hx0
      calc ((learnCoeffListPMF H hH M ε δ c rest).toOuterMeasure _).toReal
          ≤ ((learnCoeffListPMF H hH M ε δ c rest).toOuterMeasure _).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              ((learnCoeffListPMF H hH M ε δ c rest).toOuterMeasure.mono hsub)
        _ ≤ (rest.length : ℝ) * δ := hih
        _ ≤ (((0 :: rest).length : ℕ) : ℝ) * δ := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
    · let goodVal : Set ℝ := {val | |val - (pauliCoeff H s).re| ≤ ε / 2}
      let badOut : Set (PauliIdx n → ℝ) :=
        {c' | ¬ (GoodCoeffState H ε c' ∧
          (∀ x, |c x - (pauliCoeff H x).re| ≤ ε → |c' x - (pauliCoeff H x).re| ≤ ε) ∧
          (∀ x ∈ s :: rest, x ≠ 0 → |c' x - (pauliCoeff H x).re| ≤ ε))}
      have hμs_le : |(pauliCoeff H s).re| ≤ 1 := by
        calc |(pauliCoeff H s).re| ≤ ‖pauliCoeff H s‖ := Complex.abs_re_le_norm _
          _ ≤ 1 := hHcoeff s
      have hfirst :
          ((coeffLearnPMF H hH hs M (ε / 2) δ).toOuterMeasure goodValᶜ).toReal ≤ δ := by
        have hEq : goodValᶜ = {val : ℝ | ε / 2 < |val - (pauliCoeff H s).re|} := by
          ext val; simp [goodVal]
        rw [hEq]
        exact coeffLearnPMF_correct hH hTr hs hspec hμs_le (by positivity) hδ0
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (coeffLearnPMF H hH hs M (ε / 2) δ)
        (fun val ↦
          let v := if |val| ≤ ε / 2 then (0 : ℝ) else val
          learnCoeffListPMF H hH M ε δ (Function.update c s v) rest)
        goodVal badOut (mul_nonneg (Nat.cast_nonneg _) hδ0.le) fun val hval_supp hval_good ↦ by
          set v := if |val| ≤ ε / 2 then (0 : ℝ) else val
          set c₁ := Function.update c s v
          have hval_Icc := coeffLearnPMF_support_mem_Icc H hH hs M (ε / 2) δ hval_supp
          have hv_err : |v - (pauliCoeff H s).re| ≤ ε := by
            dsimp only [v]
            split_ifs with hsm
            · have htri := abs_add_le (-val) (val - (pauliCoeff H s).re)
              rw [abs_neg] at htri
              have hEq : 0 - (pauliCoeff H s).re = -val + (val - (pauliCoeff H s).re) := by ring
              rw [hEq]
              have hg : |val - (pauliCoeff H s).re| ≤ ε / 2 := hval_good
              linarith
            · have hg : |val - (pauliCoeff H s).re| ≤ ε / 2 := hval_good
              linarith
          have hc₁_good : GoodCoeffState H ε c₁ := by
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [c₁]; rw [Function.update_of_ne (Ne.symm hs)]; exact hc.1
            · intro x
              by_cases hxs : x = s
              · subst hxs
                simp only [c₁, Function.update_self]
                dsimp only [v]
                split_ifs
                · norm_num
                · exact abs_le.mpr hval_Icc
              · dsimp only [c₁]; rw [Function.update_of_ne hxs]; exact hc.2.1 x
            · intro x hcx
              by_cases hxs : x = s
              · subst hxs
                simp only [c₁, Function.update_self] at hcx ⊢
                have hgt_eps : ε / 2 < |val| := by
                  by_contra hle
                  push Not at hle
                  apply hcx; dsimp only [v]; simp [hle]
                have hμ_ne : (pauliCoeff H x).re ≠ 0 := by
                  intro h0
                  have hg : |val - (pauliCoeff H x).re| ≤ ε / 2 := hval_good
                  rw [h0, sub_zero] at hg
                  linarith
                have hmem : x ∈ pauliSupport H := by
                  rw [mem_pauliSupport_iff]
                  intro h0; apply hμ_ne; simp [h0]
                exact ⟨hmem, hv_err⟩
              · dsimp only [c₁] at hcx ⊢
                rw [Function.update_of_ne hxs] at hcx ⊢
                exact hc.2.2 x hcx
          have hih := ih c₁ hc₁_good
          have hsub : badOut ⊆
              {c' | ¬ (GoodCoeffState H ε c' ∧
                (∀ x, |c₁ x - (pauliCoeff H x).re| ≤ ε → |c' x - (pauliCoeff H x).re| ≤ ε) ∧
                (∀ x ∈ rest, x ≠ 0 → |c' x - (pauliCoeff H x).re| ≤ ε))} := by
            intro c' hc' hgood
            apply hc'
            refine ⟨hgood.1, ?_, ?_⟩
            · intro x hx
              by_cases hxs : x = s
              · subst hxs
                exact hgood.2.1 x (by simpa [c₁] using hv_err)
              · exact hgood.2.1 x (by dsimp only [c₁]; rwa [Function.update_of_ne hxs])
            · intro x hx hx0
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact hgood.2.1 x (by simpa [c₁] using hv_err)
              · exact hgood.2.2 x hmem hx0
          exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ((learnCoeffListPMF H hH M ε δ c₁ rest).toOuterMeasure.mono hsub)).trans hih
      calc ((coeffLearnPMF H hH hs M (ε / 2) δ).bind _ |>.toOuterMeasure badOut).toReal
          ≤ δ + (rest.length : ℝ) * δ := by linarith
        _ = (((s :: rest).length : ℕ) : ℝ) * δ := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Deterministic `M`-sparse truncation of a Pauli coefficient map: preserves `c 0 = 0`,
preserves `|c x| ≤ 1`, guarantees `IsMSparse M (ofRealPauli (keepTopM M c))` unconditionally,
and leaves `c` untouched whenever `c` already has `c 0 = 0` and at most `M` nonzero entries. -/
noncomputable def keepTopM {n : ℕ} (M : ℕ) (c : PauliIdx n → ℝ) : PauliIdx n → ℝ := by
  classical
  exact
    let S := Finset.univ.filter fun x : PauliIdx n ↦ x ≠ 0 ∧ c x ≠ 0
    if S.card ≤ M then
      fun x ↦ if x = 0 then 0 else c x
    else
      let K := (S.toList.take M).toFinset
      fun x ↦ if x ∈ K then c x else 0

theorem keepTopM_zero {n : ℕ} (M : ℕ) (c : PauliIdx n → ℝ) :
    keepTopM M c 0 = 0 := by
  classical
  unfold keepTopM
  dsimp only
  split_ifs with hle
  · simp
  · dsimp only
    split_ifs with hmem
    · exfalso
      rw [List.mem_toFinset] at hmem
      have hmemS : (0 : PauliIdx n) ∈
          (Finset.univ.filter fun x : PauliIdx n ↦ x ≠ 0 ∧ c x ≠ 0) :=
        Finset.mem_toList.mp (List.mem_of_mem_take hmem)
      exact (Finset.mem_filter.mp hmemS).2.1 rfl
    · rfl

theorem keepTopM_abs_le {n : ℕ} (M : ℕ) {c : PauliIdx n → ℝ} (hcb : ∀ x, |c x| ≤ 1)
    (x : PauliIdx n) : |keepTopM M c x| ≤ 1 := by
  classical
  unfold keepTopM
  dsimp only
  split_ifs with hle
  · dsimp only
    split_ifs
    · norm_num
    · exact hcb x
  · dsimp only
    split_ifs
    · exact hcb x
    · norm_num

theorem keepTopM_isMSparse {n : ℕ} (M : ℕ) (c : PauliIdx n → ℝ) :
    IsMSparse M (ofRealPauli (keepTopM M c)) := by
  classical
  rw [isMSparse_iff]
  unfold keepTopM
  dsimp only
  split_ifs with hle
  · have hsub : pauliSupport (ofRealPauli fun x ↦ if x = 0 then 0 else c x) ⊆
        Finset.univ.filter fun x : PauliIdx n ↦ x ≠ 0 ∧ c x ≠ 0 := by
      intro x hx
      rw [mem_pauliSupport_iff, pauliCoeff_ofRealPauli, Complex.ofReal_ne_zero] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_, ?_⟩
      · intro h0; subst h0; simp at hx
      · intro h0; simp [h0] at hx
    exact (Finset.card_le_card hsub).trans hle
  · let S := Finset.univ.filter fun x : PauliIdx n ↦ x ≠ 0 ∧ c x ≠ 0
    let K := (S.toList.take M).toFinset
    have hsub : pauliSupport (ofRealPauli fun x ↦ if x ∈ K then c x else 0) ⊆ K := by
      intro x hx
      rw [mem_pauliSupport_iff, pauliCoeff_ofRealPauli, Complex.ofReal_ne_zero] at hx
      by_contra hnot; simp [hnot] at hx
    calc (pauliSupport (ofRealPauli fun x ↦ if x ∈ K then c x else 0)).card
        ≤ K.card := Finset.card_le_card hsub
      _ ≤ (S.toList.take M).length := List.toFinset_card_le _
      _ ≤ M := List.length_take_le M _

theorem keepTopM_eq_self {n : ℕ} {M : ℕ} {c : PauliIdx n → ℝ}
    (hc0 : c 0 = 0) (hcard : (Finset.univ.filter fun x : PauliIdx n ↦ c x ≠ 0).card ≤ M) :
    keepTopM M c = c := by
  classical
  unfold keepTopM
  dsimp only
  have hsub : (Finset.univ.filter fun x : PauliIdx n ↦ x ≠ 0 ∧ c x ≠ 0) ⊆
      Finset.univ.filter fun x : PauliIdx n ↦ c x ≠ 0 := by
    intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
  have hle : (Finset.univ.filter fun x : PauliIdx n ↦ x ≠ 0 ∧ c x ≠ 0).card ≤ M :=
    (Finset.card_le_card hsub).trans hcard
  simp only [hle, ↓reduceIte]
  funext x
  by_cases hx : x = 0
  · subst hx; simp [hc0]
  · simp [hx]

/-! ### Algorithm 5 (`alg:intol_sparse_learn`) and Theorem 4 (`thm:intol_learn`) -/

/-- Single round `j` of Algorithm 5: run Algorithm 3 (`supportLearnPMF`), and whenever
`B.card ≤ B_cap`, run Algorithm 4 (`learnCoeffListPMF`) over `B.toList`. -/
noncomputable def sparseLearnRoundPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (M : ℕ) (ε δ : ℝ) (j : ℕ) (c : PauliIdx n → ℝ) : PMF (PauliIdx n → ℝ) :=
  let J_eff := max 1 (sparseLearnRounds ε)
  let mSamp := sparseLearnSamplesPerRound M ε δ
  let B_cap := sparseLearnNonIdCap M ε δ
  let δ_coeff := δ / (4 * (J_eff : ℝ) * (max 1 B_cap : ℝ))
  (supportLearnPMF H hH c j M mSamp).bind fun B ↦
    if B.card ≤ B_cap then
      learnCoeffListPMF H hH M ε δ_coeff c B.toList
    else
      PMF.pure c

/-- Iterating `k` hierarchical rounds `j = 0, ..., k - 1` of Algorithm 5 starting from `0`. -/
noncomputable def sparseLearnIterPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (M : ℕ) (ε δ : ℝ) : ℕ → PMF (PauliIdx n → ℝ)
  | 0 => PMF.pure 0
  | k + 1 => (sparseLearnIterPMF H hH M ε δ k).bind (sparseLearnRoundPMF H hH M ε δ k)

/-- **Algorithm 5 (`alg:intol_sparse_learn`, `main.tex:515-529`)**: runs `J = ⌈log₂(1/ε)⌉`
hierarchical rounds and outputs the `M`-sparse Hermitian matrix
`Ĥ = ofRealPauli (keepTopM M c)`. -/
noncomputable def sparseLearnPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (M : ℕ) (ε δ : ℝ) : PMF (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  (sparseLearnIterPMF H hH M ε δ (sparseLearnRounds ε)).map fun c ↦
    ofRealPauli (keepTopM M c)

/-- Worst-case (deterministic, hence also expected) total `H`-evolution time of Algorithm 5
(`main.tex:434, 531-563`). -/
noncomputable def sparseLearnTotalTime (M : ℕ) (ε δ : ℝ) : ℝ :=
  let J := sparseLearnRounds ε
  let J_eff := max 1 J
  let mSamp := sparseLearnSamplesPerRound M ε δ
  let B_cap := sparseLearnNonIdCap M ε δ
  let δ_coeff := δ / (4 * (J_eff : ℝ) * (max 1 B_cap : ℝ))
  (mSamp : ℝ) * (∑ j ∈ Finset.range J, supportLearnTime M j) +
    (J : ℝ) * (B_cap : ℝ) * coeffLearnTotalTime (ε / 2) δ_coeff

/-- Unconditional structural guarantees on every supported output `Ĥ` of Algorithm 5 (even when
`H` is NOT `M`-sparse — needed by Algorithm 6 in Section 5). -/
theorem sparseLearnPMF_support_props {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (M : ℕ) (ε δ : ℝ) {Hhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hmem : Hhat ∈ (sparseLearnPMF H hH M ε δ).support) :
    Hhat.IsHermitian ∧ Hhat.trace = 0 ∧ IsMSparse M Hhat ∧
      (∀ x : PauliIdx n, ‖pauliCoeff Hhat x‖ ≤ 1) ∧
      normFrob Hhat ≤ Real.sqrt (M : ℝ) ∧ specNorm Hhat ≤ (M : ℝ) := by
  have hiter_supp : ∀ k : ℕ, ∀ c ∈ (sparseLearnIterPMF H hH M ε δ k).support,
      c 0 = 0 ∧ ∀ x, |c x| ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro c hc
      simp only [sparseLearnIterPMF, PMF.support_pure, Set.mem_singleton_iff] at hc
      subst hc; exact ⟨rfl, fun _ ↦ by norm_num⟩
    | succ m ih =>
      intro c hc
      rw [sparseLearnIterPMF, PMF.mem_support_bind_iff] at hc
      obtain ⟨c₀, hc₀, hround⟩ := hc
      obtain ⟨h0, hb⟩ := ih c₀ hc₀
      rw [sparseLearnRoundPMF, PMF.mem_support_bind_iff] at hround
      obtain ⟨B, _, hB⟩ := hround
      split_ifs at hB
      · exact learnCoeffListPMF_support_props H hH M ε _ B.toList c₀ h0 hb c hB
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hB
        subst hB; exact ⟨h0, hb⟩
  rw [sparseLearnPMF, PMF.mem_support_map_iff] at hmem
  obtain ⟨c, hc, rfl⟩ := hmem
  obtain ⟨_, hcb⟩ := hiter_supp _ c hc
  have hHerm := ofRealPauli_isHermitian (keepTopM M c)
  have hTr : (ofRealPauli (keepTopM M c)).trace = 0 := by
    rw [trace_ofRealPauli, keepTopM_zero]; simp
  have hSp := keepTopM_isMSparse M c
  have hcoeff : ∀ x : PauliIdx n, ‖pauliCoeff (ofRealPauli (keepTopM M c)) x‖ ≤ 1 := fun x ↦ by
    rw [pauliCoeff_ofRealPauli, Complex.norm_real]
    exact keepTopM_abs_le M hcb x
  obtain ⟨hFrob, _, _, hSpec⟩ := sparse_norm_bounds hSp zero_le_one hcoeff
  rw [mul_one] at hFrob hSpec
  exact ⟨hHerm, hTr, hSp, hcoeff, hFrob, hSpec⟩

/-- Helper bounding Algorithm 5's round count, sample count, and non-identity cap when `ε < 1`. -/
private theorem sparseLearn_params_le {M : ℕ} (hM : 0 < M)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεlt : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let L := Real.log (8 * (M : ℝ) / (ε * δ))
    let J := sparseLearnRounds ε
    let mSamp := sparseLearnSamplesPerRound M ε δ
    let B_cap := sparseLearnNonIdCap M ε δ
    2 ≤ L ∧ 0 < J ∧ (J : ℝ) < Real.log (2 / ε) / Real.log 2 ∧
      (J : ℝ) ≤ 2 * L ∧ (J : ℝ) ≤ 2 / ε ∧
      (mSamp : ℝ) ≤ 1025 * (M : ℝ) ^ 2 * L ∧ 0 < B_cap ∧ (B_cap : ℝ) ≤ 172 * (M : ℝ) * L := by
  intro L J mSamp B_cap
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have harg16 : (16 : ℝ) ≤ 8 * (M : ℝ) / (ε * δ) := by
    rw [le_div_iff₀ (mul_pos hε0 hδ0)]
    have hεd : ε * δ ≤ 1 * (1 / 2) := mul_le_mul hεlt.le hδ1 hδ0.le zero_le_one
    nlinarith
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h1 := Real.log_le_log (by norm_num) harg16
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rwa [Real.log_lt_iff_lt_exp zero_lt_two]
  have hJpos : 0 < J := by
    change 0 < sparseLearnRounds ε
    rw [sparseLearnRounds_eq_of_lt hεlt, Nat.ceil_pos]
    exact div_pos (Real.log_pos ((one_lt_div hε0).mpr hεlt)) (by linarith)
  have hJ_lt_log : (J : ℝ) < Real.log (2 / ε) / Real.log 2 := by
    change (sparseLearnRounds ε : ℝ) < _
    rw [sparseLearnRounds_eq_of_lt hεlt]
    have hceil := Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg ((one_le_div hε0).mpr hεlt.le)) (by linarith))
    have hsplit : Real.log (2 / ε) / Real.log 2 = Real.log (1 / ε) / Real.log 2 + 1 := by
      have h2e : 2 / ε = 2 * (1 / ε) := by ring
      rw [h2e, Real.log_mul (by norm_num) (div_pos one_pos hε0).ne', add_div,
        div_self (by linarith)]
      ring
    linarith
  have hJ_le_2L : (J : ℝ) ≤ 2 * L := by
    have h2e_le : 2 / ε ≤ 8 * (M : ℝ) / (ε * δ) := by
      rw [div_le_div_iff₀ hε0 (mul_pos hε0 hδ0)]; nlinarith
    have hlog_le : Real.log (2 / ε) ≤ L := Real.log_le_log (by positivity) h2e_le
    have hdiv : Real.log (2 / ε) / Real.log 2 ≤ 2 * Real.log (2 / ε) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
      nlinarith
    linarith
  have hJ_le_2e : (J : ℝ) ≤ 2 / ε := by
    have hlog_half : Real.log (2 / ε) ≤ (2 / ε) / 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 / ε by positivity)
      have h2e : 2 / ε = 2 * (1 / ε) := by ring
      rw [h2e, Real.log_mul (by norm_num) (div_pos one_pos hε0).ne']
      linarith
    have hdiv : Real.log (2 / ε) / Real.log 2 ≤ 2 / ε := by
      rw [div_le_iff₀ (by linarith)]
      have hpos : 0 < 2 / ε := div_pos zero_lt_two hε0
      nlinarith
    linarith
  have hJe_eq : max 1 (J : ℝ) = (J : ℝ) := max_eq_right (by exact_mod_cast hJpos)
  have hlog_mS : Real.log (4 * (M : ℝ) * max 1 (J : ℝ) / δ) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [hJe_eq, div_le_div_iff₀ hδ0 (mul_pos hε0 hδ0)]
    have hm := mul_le_mul_of_nonneg_left hJ_le_2e
      (show (0 : ℝ) ≤ 4 * (M : ℝ) * (ε * δ) by positivity)
    have hsimp : 4 * (M : ℝ) * (ε * δ) * (2 / ε) = 8 * (M : ℝ) * δ := by
      field_simp [hε0.ne']; ring
    linarith
  have hmSamp_le : (mSamp : ℝ) ≤ 1025 * (M : ℝ) ^ 2 * L := by
    set X := 1024 * (M : ℝ) ^ 2 * Real.log (4 * (M : ℝ) * (max 1 J : ℝ) / δ)
    have hX_le : X ≤ 1024 * (M : ℝ) ^ 2 * L :=
      mul_le_mul_of_nonneg_left hlog_mS (by positivity)
    have hm1 : 1 ≤ 1024 * (M : ℝ) ^ 2 * L := by nlinarith
    change (sparseLearnSamplesPerRound M ε δ : ℝ) ≤ _
    rw [sparseLearnSamplesPerRound_eq]
    change ((max 1 (Nat.ceil X) : ℕ) : ℝ) ≤ 1025 * (M : ℝ) ^ 2 * L
    rw [Nat.cast_max, Nat.cast_one, max_le_iff]
    constructor
    · nlinarith
    · by_cases hnn : 0 ≤ X
      · have hc := Nat.ceil_lt_add_one hnn
        nlinarith
      · push Not at hnn
        rw [Nat.ceil_eq_zero.mpr hnn.le, Nat.cast_zero]
        positivity
  have hB_pos : 0 < B_cap := by
    change 0 < sparseLearnNonIdCap M ε δ
    rw [sparseLearnNonIdCap_eq, Nat.ceil_pos]
    have hmpos : 0 < mSamp := by
      change 0 < sparseLearnSamplesPerRound M ε δ
      rw [sparseLearnSamplesPerRound_eq]
      exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    positivity
  have hB_le : (B_cap : ℝ) ≤ 172 * (M : ℝ) * L := by
    change (sparseLearnNonIdCap M ε δ : ℝ) ≤ _
    rw [sparseLearnNonIdCap_eq]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (mSamp : ℝ) / (6 * (M : ℝ)) by positivity)
    have hdiv : (mSamp : ℝ) / (6 * (M : ℝ)) ≤ 1025 * (M : ℝ) * L / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  exact ⟨hL_ge2, hJpos, hJ_lt_log, hJ_le_2L, hJ_le_2e, hmSamp_le, hB_pos, hB_le⟩

/-- Helper bounding Algorithm 4's per-round shot count inside Algorithm 5. -/
private theorem sparseLearn_shots_le {M : ℕ} (hM : 0 < M)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεlt : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let L := Real.log (8 * (M : ℝ) / (ε * δ))
    let J_eff := max 1 (sparseLearnRounds ε)
    let B_cap := sparseLearnNonIdCap M ε δ
    let δ_coeff := δ / (4 * (J_eff : ℝ) * (max 1 B_cap : ℝ))
    (coeffLearnShotsPerRound (ε / 2) δ_coeff : ℝ) ≤ 1401 * L := by
  intro L J_eff B_cap δ_coeff
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hL_ge2, hJpos, _, _, hJ_le_2e, _, hB_pos, hB_le⟩ :=
    sparseLearn_params_le hM hε0 hεlt hδ0 hδ1
  set J := sparseLearnRounds ε
  have hJe_eq : J_eff = J := max_eq_right hJpos
  have hK_le : (max 1 (coeffLearnRounds (ε / 2)) : ℝ) ≤ 16 / ε := by
    have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have hε2 : ε / 2 < 1 := by linarith
    have hKc : (coeffLearnRounds (ε / 2) : ℝ) < Real.log (4 / ε) / Real.log (3 / 2) + 1 := by
      rw [coeffLearnRounds_eq_of_lt hε2]
      have h4 : 2 / (ε / 2) = 4 / ε := by ring
      rw [h4]
      exact Nat.ceil_lt_add_one (div_nonneg
        (Real.log_nonneg (by rw [one_le_div hε0]; linarith)) (by linarith))
    have hlog4 : Real.log (4 / ε) ≤ 4 / ε := by
      have := Real.log_le_sub_one_of_pos (show 0 < 4 / ε by positivity)
      linarith
    have hdiv3 : Real.log (4 / ε) / Real.log (3 / 2) ≤ 12 / ε := by
      rw [div_le_iff₀ (by linarith)]
      have h12 : 4 / ε ≤ 12 / ε * Real.log (3 / 2) := by
        rw [show (12 : ℝ) / ε = 3 * (4 / ε) by ring]
        nlinarith [div_pos zero_lt_four hε0]
      linarith
    rw [max_le_iff]
    constructor
    · rw [le_div_iff₀ hε0]; linarith
    · have h1e : 1 ≤ 1 / ε := (one_le_div hε0).mpr hεlt.le
      have h16 : 16 / ε = 12 / ε + 4 * (1 / ε) := by ring
      linarith
  set A := 8 * (M : ℝ) / (ε * δ)
  have harg16 : (16 : ℝ) ≤ A := by
    rw [le_div_iff₀ (mul_pos hε0 hδ0)]
    have hεd : ε * δ ≤ 1 * (1 / 2) := mul_le_mul hεlt.le hδ1 hδ0.le zero_le_one
    nlinarith
  have hL_le_A : L ≤ A := by
    have := Real.log_le_sub_one_of_pos (show 0 < A by positivity)
    linarith
  have hmaxB : (max 1 (B_cap : ℝ)) = (B_cap : ℝ) := max_eq_right (by exact_mod_cast hB_pos)
  have hδc_pos : 0 < δ_coeff := by
    dsimp only [δ_coeff]; rw [hmaxB, hJe_eq]
    have : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJpos
    have : (0 : ℝ) < (B_cap : ℝ) := Nat.cast_pos.mpr hB_pos
    positivity
  have harg_le : 4 * (max 1 (coeffLearnRounds (ε / 2)) : ℝ) / δ_coeff ≤ A ^ 7 := by
    have hrew : 4 * (max 1 (coeffLearnRounds (ε / 2)) : ℝ) / δ_coeff =
        16 * (max 1 (coeffLearnRounds (ε / 2)) : ℝ) * (J : ℝ) * (B_cap : ℝ) / δ := by
      dsimp only [δ_coeff]
      rw [hmaxB, hJe_eq]
      have hJp : (J : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJpos).ne'
      have hBp : (B_cap : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB_pos).ne'
      field_simp [hδ0.ne', hJp, hBp]
      ring
    rw [hrew]
    have hstep1 : 16 * (max 1 (coeffLearnRounds (ε / 2)) : ℝ) * (J : ℝ) * (B_cap : ℝ) / δ ≤
        16 * (16 / ε) * (2 / ε) * (172 * (M : ℝ) * L) / δ := by
      apply div_le_div_of_nonneg_right _ hδ0.le
      have h1 := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 16)
      have h2 := mul_le_mul h1 hJ_le_2e (Nat.cast_nonneg J) (by positivity)
      exact mul_le_mul h2 hB_le (Nat.cast_nonneg B_cap) (by positivity)
    have hstep2 : 16 * (16 / ε) * (2 / ε) * (172 * (M : ℝ) * L) / δ ≤
        704512 * (M : ℝ) ^ 2 / (ε ^ 3 * δ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hL_le_A
        (show 0 ≤ 16 * (16 / ε) * (2 / ε) * (172 * (M : ℝ)) / δ by positivity)
      have hEq1 : 16 * (16 / ε) * (2 / ε) * (172 * (M : ℝ)) / δ * L =
          16 * (16 / ε) * (2 / ε) * (172 * (M : ℝ) * L) / δ := by ring
      have hEq2 : 16 * (16 / ε) * (2 / ε) * (172 * (M : ℝ)) / δ * A =
          704512 * (M : ℝ) ^ 2 / (ε ^ 3 * δ ^ 2) := by
        dsimp only [A]; field_simp [hε0.ne', hδ0.ne']; ring
      linarith
    have hstep3 : 704512 * (M : ℝ) ^ 2 / (ε ^ 3 * δ ^ 2) ≤ A ^ 7 := by
      have hA7 : A ^ 7 = (8 : ℝ) ^ 7 * (M : ℝ) ^ 7 / (ε ^ 7 * δ ^ 7) := by
        dsimp only [A]; rw [div_pow, mul_pow, mul_pow]
      rw [hA7, div_le_div_iff₀ (by positivity) (by positivity)]
      have hM27 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 7 := pow_le_pow_right₀ hM1 (by norm_num)
      have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hεlt.le
      have hδ5 : δ ^ 5 ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
      have hprod1 : ε ^ 4 * δ ^ 5 ≤ 1 := by
        have h := mul_le_mul hε4 hδ5 (by positivity) zero_le_one
        rwa [mul_one] at h
      have hMcoeff : 704512 * (M : ℝ) ^ 2 ≤ (8 : ℝ) ^ 7 * (M : ℝ) ^ 7 := by
        have h7 : (704512 : ℝ) ≤ (8 : ℝ) ^ 7 := by norm_num
        exact mul_le_mul h7 hM27 (by positivity) (by positivity)
      have hrew1 : 704512 * (M : ℝ) ^ 2 * (ε ^ 7 * δ ^ 7) =
          (704512 * (M : ℝ) ^ 2) * (ε ^ 4 * δ ^ 5) * (ε ^ 3 * δ ^ 2) := by ring
      have hrew2 : (8 : ℝ) ^ 7 * (M : ℝ) ^ 7 * (ε ^ 3 * δ ^ 2) =
          ((8 : ℝ) ^ 7 * (M : ℝ) ^ 7) * 1 * (ε ^ 3 * δ ^ 2) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hMcoeff hprod1 (by positivity) (by positivity)) (by positivity)
    exact hstep1.trans (hstep2.trans hstep3)
  have hlog_N : Real.log (4 * (max 1 (coeffLearnRounds (ε / 2)) : ℝ) / δ_coeff) ≤ 7 * L := by
    calc Real.log (4 * (max 1 (coeffLearnRounds (ε / 2)) : ℝ) / δ_coeff)
        ≤ Real.log (A ^ 7) := Real.log_le_log (by positivity) harg_le
      _ = 7 * L := by rw [Real.log_pow]; norm_num; rfl
  set Y := 200 * Real.log (4 * (max 1 (coeffLearnRounds (ε / 2)) : ℝ) / δ_coeff)
  rw [coeffLearnShotsPerRound_eq]
  change ((max 1 (Nat.ceil Y) : ℕ) : ℝ) ≤ 1401 * L
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  constructor
  · linarith
  · have h200 : Y ≤ 1400 * L := by dsimp only [Y]; linarith
    by_cases hnn : 0 ≤ Y
    · have hc := Nat.ceil_lt_add_one hnn; linarith
    · push Not at hnn
      rw [Nat.ceil_eq_zero.mpr hnn.le, Nat.cast_zero]; linarith

/-- Explicit `O~(M / ε)` upper bound on `sparseLearnTotalTime M ε δ`. -/
theorem sparseLearnTotalTime_le {M : ℕ} (hM : 0 < M)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    sparseLearnTotalTime M ε δ ≤
      12000000 * ((M : ℝ) / ε) * Real.log (8 * (M : ℝ) / (ε * δ)) ^ 3 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set L := Real.log (8 * (M : ℝ) / (ε * δ)) with hL_def
  have harg16 : (16 : ℝ) ≤ 8 * (M : ℝ) / (ε * δ) := by
    rw [le_div_iff₀ (mul_pos hε0 hδ0)]
    have hεd : ε * δ ≤ 1 * (1 / 2) := mul_le_mul hε1 hδ1 hδ0.le zero_le_one
    nlinarith
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h1 := Real.log_le_log (by norm_num) harg16
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  by_cases hεlt : ε < 1
  · unfold sparseLearnTotalTime
    set J := sparseLearnRounds ε
    set J_eff := max 1 J
    set mSamp := sparseLearnSamplesPerRound M ε δ
    set B_cap := sparseLearnNonIdCap M ε δ
    set δ_coeff := δ / (4 * (J_eff : ℝ) * (max 1 B_cap : ℝ))
    obtain ⟨_, _, hJ_lt_log, hJ_le_2L, _, hmSamp_le, _, hB_le⟩ :=
      sparseLearn_params_le hM hε0 hεlt hδ0 hδ1
    have hNexp_le : (coeffLearnShotsPerRound (ε / 2) δ_coeff : ℝ) ≤ 1401 * L :=
      sparseLearn_shots_le hM hε0 hεlt hδ0 hδ1
    have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hT1_le : (mSamp : ℝ) * (∑ j ∈ Finset.range J, supportLearnTime M j) ≤
        513 * ((M : ℝ) / ε) * L := by
      have hsum_geom : ∑ j ∈ Finset.range J, supportLearnTime M j =
          ((2 : ℝ) ^ J - 1) / (4 * (M : ℝ)) := by
        simp only [supportLearnTime_eq, ← Finset.sum_div]
        congr 1
        have hg := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) J
        linarith
      have h2J_le : (2 : ℝ) ^ J ≤ 2 / ε := by
        have h1 : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
          rw [← Real.exp_log (pow_pos zero_lt_two J), Real.log_pow]
        rw [h1, ← Real.exp_log (div_pos zero_lt_two hε0)]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right hJ_lt_log.le hlog2.le
        rwa [div_mul_cancel₀ _ hlog2.ne'] at hm
      rw [hsum_geom]
      calc (mSamp : ℝ) * (((2 : ℝ) ^ J - 1) / (4 * (M : ℝ)))
          ≤ (1025 * (M : ℝ) ^ 2 * L) * ((2 / ε) / (4 * (M : ℝ))) := by
            refine mul_le_mul hmSamp_le (div_le_div_of_nonneg_right (by linarith) (by positivity))
              (div_nonneg (by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
                linarith) (by positivity)) (by positivity)
        _ = (1025 / 2) * ((M : ℝ) / ε) * L := by field_simp [hMpos.ne', hε0.ne']; ring
        _ ≤ 513 * ((M : ℝ) / ε) * L := by
            have : 0 ≤ ((M : ℝ) / ε) * L := by positivity
            linarith
    have hcoeffT_le : coeffLearnTotalTime (ε / 2) δ_coeff ≤ 33624 * L / ε := by
      have h1 := coeffLearnTotalTime_le (δ := δ_coeff) (by positivity : 0 < ε / 2) (by linarith)
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      calc coeffLearnTotalTime (ε / 2) δ_coeff
          ≤ 3 * Real.pi * (coeffLearnShotsPerRound (ε / 2) δ_coeff : ℝ) / (ε / 2) := h1
        _ ≤ 3 * 4 * (1401 * L) / (ε / 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hm1 : 3 * Real.pi ≤ 3 * 4 := by linarith
            exact mul_le_mul hm1 hNexp_le (Nat.cast_nonneg _) (by norm_num)
        _ = 33624 * L / ε := by ring
    have hT2_le : (J : ℝ) * (B_cap : ℝ) * coeffLearnTotalTime (ε / 2) δ_coeff ≤
        11566656 * ((M : ℝ) / ε) * L ^ 3 := by
      have h1 := mul_le_mul hJ_le_2L hB_le (Nat.cast_nonneg B_cap) (by positivity)
      have h2 := mul_le_mul h1 hcoeffT_le (coeffLearnTotalTime_nonneg _ _) (by positivity)
      refine h2.trans_eq ?_
      ring
    have hL_le_L3 : L ≤ L ^ 3 := by
      have hsq : 4 ≤ L ^ 2 := by nlinarith
      nlinarith
    have hT1_L3 : 513 * ((M : ℝ) / ε) * L ≤ 513 * ((M : ℝ) / ε) * L ^ 3 :=
      mul_le_mul_of_nonneg_left hL_le_L3 (by positivity)
    have hmain : (513 + 11566656 : ℝ) * ((M : ℝ) / ε) * L ^ 3 ≤
        12000000 * ((M : ℝ) / ε) * L ^ 3 := by
      have : 0 ≤ ((M : ℝ) / ε) * L ^ 3 := by positivity
      linarith
    linarith
  · have hJ0 : sparseLearnRounds ε = 0 := sparseLearnRounds_eq_zero_of_ge hεlt
    rw [sparseLearnTotalTime, hJ0]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_mul, add_zero]
    positivity

/-- **Theorem 4 (Sparsity Learning)** (`thm:intol_learn`, `main.tex:430-435`):
for any traceless Hermitian `M`-sparse `n`-qubit Hamiltonian `H` (`M ≥ 1`) with all Pauli
coefficients bounded by `|μ_x| ≤ 1`, and any `0 < ε ≤ 1`, `0 < δ ≤ 1/2`, Algorithm 5
(`sparseLearnPMF`) outputs a traceless Hermitian `M`-sparse approximation `Ĥ` satisfying
`∀ x, ‖pauliCoeff H x - pauliCoeff Ĥ x‖ ≤ ε` with probability at least `1 - δ`, and deterministic
(hence also expected) total evolution time `≤ 12000000 (M / ε) log³(8 M / (ε δ)) = O~(M / ε)`. -/
theorem thm_intol_learn {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {M : ℕ} (hM : 0 < M) (hSp : IsMSparse M H)
    (hcoeff : ∀ x : PauliIdx n, ‖pauliCoeff H x‖ ≤ 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ((sparseLearnPMF H hH M ε δ).toOuterMeasure
      {Hhat | Hhat.IsHermitian ∧ Hhat.trace = 0 ∧ IsMSparse M Hhat ∧
        ∀ x : PauliIdx n, ‖pauliCoeff H x - pauliCoeff Hhat x‖ ≤ ε}).toReal ≥ 1 - δ ∧
      sparseLearnTotalTime M ε δ ≤
        12000000 * ((M : ℝ) / ε) * Real.log (8 * (M : ℝ) / (ε * δ)) ^ 3 := by
  refine ⟨?_, sparseLearnTotalTime_le hM hε0 hε1 hδ0 hδ1⟩
  have hH_spec : specNorm H ≤ (M : ℝ) := by
    have hb := (sparse_norm_bounds hSp zero_le_one hcoeff).2.2.2
    rwa [mul_one] at hb
  set J := sparseLearnRounds ε with hJ_def
  set J_eff := max 1 J with hJe_def
  have hJe_pos : (0 : ℝ) < (J_eff : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  -- Round-`k` loop invariant `Inv k c`.
  let Inv (k : ℕ) (c : PauliIdx n → ℝ) : Prop :=
    GoodCoeffState H ε c ∧
      ∀ x : PauliIdx n, (2 : ℝ)⁻¹ ^ k < ‖pauliCoeff H x‖ →
        |c x - (pauliCoeff H x).re| ≤ ε
  -- Inductively bound the probability that `Inv k c` fails after `k ≤ J` rounds.
  have hiter : ∀ k : ℕ, k ≤ J →
      ((sparseLearnIterPMF H hH M ε δ k).toOuterMeasure {c | ¬ Inv k c}).toReal ≤
        (k : ℝ) * (δ / (J_eff : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [sparseLearnIterPMF, Nat.cast_zero, zero_mul]
      have hnot : (0 : PauliIdx n → ℝ) ∉ {c | ¬ Inv 0 c} := by
        simp only [Set.mem_ofPred_eq, not_not, Inv, GoodCoeffState]
        refine ⟨⟨rfl, fun _ ↦ by norm_num, fun _ hx ↦ absurd rfl hx⟩, fun x hgt ↦ ?_⟩
        exfalso
        have h1 := hcoeff x
        rw [pow_zero] at hgt
        linarith
      simp only [PMF.toOuterMeasure_pure_apply, hnot, ↓reduceIte, ENNReal.toReal_zero, le_refl]
    | succ m ih =>
      have hm_lt : m < J := Nat.lt_of_succ_le hk
      have hε_le_pow : ε ≤ (2 : ℝ)⁻¹ ^ m := by
        have hεlt : ε < 1 := by
          by_contra hge
          have hJ0 : J = 0 := sparseLearnRounds_eq_zero_of_ge hge
          omega
        have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hm_le_log : (m : ℝ) < Real.log (1 / ε) / Real.log 2 := by
          by_contra hge
          push Not at hge
          have hceil_le : Nat.ceil (Real.log (1 / ε) / Real.log 2) ≤ m :=
            Nat.ceil_le.mpr hge
          have hJeq : J = Nat.ceil (Real.log (1 / ε) / Real.log 2) :=
            sparseLearnRounds_eq_of_lt hεlt
          omega
        have h2m_lt : (2 : ℝ) ^ m ≤ 1 / ε := by
          have h1 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
            rw [← Real.exp_log (pow_pos zero_lt_two m), Real.log_pow]
          rw [h1, ← Real.exp_log (div_pos one_pos hε0)]
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hm_le_log.le hlog2.le
          rwa [div_mul_cancel₀ _ hlog2.ne'] at hm
        rw [inv_pow]
        have hinv := inv_anti₀ (pow_pos zero_lt_two m) h2m_lt
        rwa [one_div, inv_inv] at hinv
      let pre : Set (PauliIdx n → ℝ) := {c | Inv m c}
      let fail : Set (PauliIdx n → ℝ) := {c | ¬ Inv (m + 1) c}
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (sparseLearnIterPMF H hH M ε δ m) (sparseLearnRoundPMF H hH M ε δ m)
        pre fail (div_nonneg hδ0.le hJe_pos.le) fun c _ hc ↦ by
          obtain ⟨hgc, hacc⟩ := hc
          have hres : ∀ x : PauliIdx n, ‖pauliCoeff (H - ofRealPauli c) x‖ ≤ (2 : ℝ)⁻¹ ^ m := by
            intro x
            rw [pauliCoeff_sub, pauliCoeff_ofRealPauli,
              pauliCoeff_eq_ofReal_re_of_isHermitian hH x, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            by_cases hcx : c x = 0
            · rw [hcx, zero_sub, abs_neg]
              by_cases hgt : (2 : ℝ)⁻¹ ^ m < ‖pauliCoeff H x‖
              · have := hacc x hgt
                rw [hcx, zero_sub, abs_neg] at this
                exact this.trans hε_le_pow
              · push Not at hgt
                rw [abs_re_pauliCoeff_eq_norm_of_isHermitian hH x]
                exact hgt
            · exact (hgc.2.2 x hcx).2.trans hε_le_pow
          set mSamp := sparseLearnSamplesPerRound M ε δ
          set B_cap := sparseLearnNonIdCap M ε δ
          set δ_coeff := δ / (4 * (J_eff : ℝ) * (max 1 B_cap : ℝ))
          let goodB : Set (Finset (PauliIdx n)) :=
            {B | B.card ≤ B_cap ∧
              ∀ x : PauliIdx n, x ≠ 0 →
                (2 : ℝ)⁻¹ ^ (m + 1) < ‖pauliCoeff (H - ofRealPauli c) x‖ → x ∈ B}
          have hsupp_err :
              ((supportLearnPMF H hH c m M mSamp).toOuterMeasure goodBᶜ).toReal ≤
                δ / (2 * (J_eff : ℝ)) := by
            have hEq : goodBᶜ = {B | ¬ (B.card ≤ B_cap ∧
                ∀ x : PauliIdx n, x ≠ 0 →
                  (2 : ℝ)⁻¹ ^ (m + 1) < ‖pauliCoeff (H - ofRealPauli c) x‖ → x ∈ B)} := by
              ext B; simp [goodB]
            rw [hEq]
            exact supportLearnPMF_correct hH hTr hM hSp hcoeff hgc.1 hgc.2.1
              (fun x hx ↦ (hgc.2.2 x hx).1) hres hδ0
          have hbind_r := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
            (supportLearnPMF H hH c m M mSamp)
            (fun B ↦ if B.card ≤ B_cap then
                learnCoeffListPMF H hH M ε δ_coeff c B.toList
              else PMF.pure c)
            goodB fail (div_nonneg hδ0.le (by positivity : (0 : ℝ) ≤ 4 * (J_eff : ℝ)))
            fun B _ hB ↦ by
              obtain ⟨hBcard, hBcov⟩ := hB
              simp only [hBcard, ↓reduceIte]
              have hmp : (0 : ℝ) < max 1 (B_cap : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
              have hδc_pos : 0 < δ_coeff := by
                dsimp only [δ_coeff]
                positivity
              have hlist := learnCoeffListPMF_correct hH hTr hH_spec hcoeff hε0 hδc_pos
                B.toList c hgc
              have hsub : fail ⊆
                  {c' | ¬ (GoodCoeffState H ε c' ∧
                    (∀ x, |c x - (pauliCoeff H x).re| ≤ ε → |c' x - (pauliCoeff H x).re| ≤ ε) ∧
                    (∀ x ∈ B.toList, x ≠ 0 → |c' x - (pauliCoeff H x).re| ≤ ε))} := by
                intro c' hc' hgood
                apply hc'
                refine ⟨hgood.1, fun x hgt ↦ ?_⟩
                by_cases hcx : c x = 0
                · have hx0 : x ≠ 0 := by
                    intro h0; subst h0
                    have hz := pauliCoeff_zero_idx_of_trace_zero hTr
                    rw [hz, norm_zero] at hgt
                    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
                    linarith
                  have hres_gt : (2 : ℝ)⁻¹ ^ (m + 1) < ‖pauliCoeff (H - ofRealPauli c) x‖ := by
                    rw [pauliCoeff_sub, pauliCoeff_ofRealPauli, hcx, Complex.ofReal_zero, sub_zero]
                    exact hgt
                  exact hgood.2.2 x (Finset.mem_toList.mpr (hBcov x hx0 hres_gt)) hx0
                · exact hgood.2.1 x (hgc.2.2 x hcx).2
              have hlen_le : (B.toList.length : ℝ) * δ_coeff ≤ δ / (4 * (J_eff : ℝ)) := by
                rw [Finset.length_toList]
                have h1 : (B.card : ℝ) ≤ max 1 (B_cap : ℝ) :=
                  (Nat.cast_le.mpr hBcard).trans (le_max_right 1 (B_cap : ℝ))
                calc (B.card : ℝ) * δ_coeff
                    ≤ max 1 (B_cap : ℝ) * (δ / (4 * (J_eff : ℝ) * max 1 (B_cap : ℝ))) :=
                      mul_le_mul_of_nonneg_right h1 hδc_pos.le
                  _ = δ / (4 * (J_eff : ℝ)) := by
                      field_simp [hJe_pos.ne', hmp.ne']
              exact ((ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                ((learnCoeffListPMF H hH M ε δ_coeff c B.toList).toOuterMeasure.mono hsub)).trans
                  hlist).trans hlen_le
          have hround_eq : sparseLearnRoundPMF H hH M ε δ m c =
              (supportLearnPMF H hH c m M mSamp).bind fun B ↦
                if B.card ≤ B_cap then
                  learnCoeffListPMF H hH M ε δ_coeff c B.toList
                else PMF.pure c := rfl
          rw [hround_eq]
          have h34 : δ / (2 * (J_eff : ℝ)) + δ / (4 * (J_eff : ℝ)) ≤ δ / (J_eff : ℝ) := by
            have : δ / (2 * (J_eff : ℝ)) + δ / (4 * (J_eff : ℝ)) =
                (3 / 4) * (δ / (J_eff : ℝ)) := by ring
            have : 0 ≤ δ / (J_eff : ℝ) := by positivity
            linarith
          linarith
      have hcompl : preᶜ = {c | ¬ Inv m c} := by ext c; simp [pre]
      rw [hcompl] at hbind
      have hih := ih (Nat.le_of_succ_le hk)
      rw [sparseLearnIterPMF]
      have hstep : ((sparseLearnIterPMF H hH M ε δ m |>.bind
          (sparseLearnRoundPMF H hH M ε δ m)).toOuterMeasure fail).toReal ≤
          (m : ℝ) * (δ / (J_eff : ℝ)) + δ / (J_eff : ℝ) := by linarith
      refine hstep.trans_eq ?_
      push_cast; ring
  -- After `J` rounds, `(2 : ℝ)⁻¹ ^ J ≤ ε` and `Inv J c` implies full correctness.
  have h2J_le : (2 : ℝ)⁻¹ ^ J ≤ ε := by
    by_cases hεlt : ε < 1
    · have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hJ_ge : Real.log (1 / ε) / Real.log 2 ≤ (J : ℝ) := by
        rw [hJ_def, sparseLearnRounds_eq_of_lt hεlt]; exact Nat.le_ceil _
      have h2J_ge : 1 / ε ≤ (2 : ℝ) ^ J := by
        have h1 : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
          rw [← Real.exp_log (pow_pos zero_lt_two J), Real.log_pow]
        rw [h1, ← Real.exp_log (div_pos one_pos hε0)]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right hJ_ge hlog2.le
        rwa [div_mul_cancel₀ _ hlog2.ne'] at hm
      rw [inv_pow]
      have hinv := inv_anti₀ (div_pos one_pos hε0) h2J_ge
      rwa [one_div, inv_inv] at hinv
    · have hJ0 : J = 0 := sparseLearnRounds_eq_zero_of_ge hεlt
      rw [hJ0, pow_zero]
      linarith
  let goodMat : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    {Hhat | Hhat.IsHermitian ∧ Hhat.trace = 0 ∧ IsMSparse M Hhat ∧
      ∀ x : PauliIdx n, ‖pauliCoeff H x - pauliCoeff Hhat x‖ ≤ ε}
  have hbad_le : ((sparseLearnPMF H hH M ε δ).toOuterMeasure goodMatᶜ).toReal ≤ δ := by
    have hsub : (fun c ↦ ofRealPauli (keepTopM M c)) ⁻¹' goodMatᶜ ⊆ {c | ¬ Inv J c} := by
      intro c hc hinv
      apply hc
      obtain ⟨hgc, hacc⟩ := hinv
      have hcard_c : (Finset.univ.filter fun x : PauliIdx n ↦ c x ≠ 0).card ≤ M := by
        have hsub_s : (Finset.univ.filter fun x : PauliIdx n ↦ c x ≠ 0) ⊆ pauliSupport H := by
          intro x hx; exact (hgc.2.2 x (Finset.mem_filter.mp hx).2).1
        exact (Finset.card_le_card hsub_s).trans (isMSparse_iff.mp hSp)
      have hkeep : keepTopM M c = c := keepTopM_eq_self hgc.1 hcard_c
      simp only [goodMat, Set.mem_ofPred_eq, hkeep]
      refine ⟨ofRealPauli_isHermitian c, by rw [trace_ofRealPauli, hgc.1]; simp, ?_, ?_⟩
      · rw [isMSparse_iff]
        have hsub_s : pauliSupport (ofRealPauli c) ⊆ pauliSupport H := by
          intro x hx
          rw [mem_pauliSupport_iff, pauliCoeff_ofRealPauli, Complex.ofReal_ne_zero] at hx
          exact (hgc.2.2 x hx).1
        exact (Finset.card_le_card hsub_s).trans (isMSparse_iff.mp hSp)
      · intro x
        rw [pauliCoeff_ofRealPauli, pauliCoeff_eq_ofReal_re_of_isHermitian hH x,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        by_cases hgt : (2 : ℝ)⁻¹ ^ J < ‖pauliCoeff H x‖
        · exact hacc x hgt
        · push Not at hgt
          by_cases hcx : c x = 0
          · rw [hcx, zero_sub, abs_neg, abs_re_pauliCoeff_eq_norm_of_isHermitian hH x]
            exact hgt.trans h2J_le
          · exact (hgc.2.2 x hcx).2
    rw [sparseLearnPMF, PMF.toOuterMeasure_map_apply]
    have h1 := (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((sparseLearnIterPMF H hH M ε δ J).toOuterMeasure.mono hsub)).trans (hiter J le_rfl)
    have hJ_le_Je : (J : ℝ) ≤ (J_eff : ℝ) := Nat.cast_le.mpr (le_max_right 1 J)
    calc ((sparseLearnIterPMF H hH M ε δ J).toOuterMeasure _).toReal
        ≤ (J : ℝ) * (δ / (J_eff : ℝ)) := h1
      _ ≤ (J_eff : ℝ) * (δ / (J_eff : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ_le_Je (by positivity)
      _ = δ := mul_div_cancel₀ δ hJe_pos.ne'
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (sparseLearnPMF H hH M ε δ) goodMat
  linarith

end Papers.arxiv_2509_07937
