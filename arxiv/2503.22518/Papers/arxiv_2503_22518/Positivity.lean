module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22518.Lagrange

/-!
# Strict Positivity, Lower Exponential Bounds, and Sequence Asymptotics (`arXiv:2503.22518`)

Provides shared probability bounds and coordinate-ratio convergence lemmas supporting the
asymptotic upper bound, lower bound, and main limit theorems for `arXiv:2503.22518`:
- Upper bound `P(T = n) ≤ 1` for all `p ∈ Δ_m` and `n : Fin m → ℕ`.
- Exponential lower bound `a₀ a₁^{|n|} ≤ P(T = n)` and strict positivity `0 < P(T = n)` for
  all strictly positive count vectors `n ≥ 1` whenever `P(X_{i, j} = 0) > 0` and
  `P(X_{i, j} = 1) > 0` for all `i, j ∈ Fin m`.
- Coordinate-proportion convergence `n_{N, i} / |n_N| → ρ_i` and eventual strict coordinate
  positivity `n_{N, i} ≥ 1` under `SequenceAssumption nSeq ρ` when `ρ_i > 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.totalProgenyProb_le_one`: uniform upper bound `P(T = n) ≤ 1`.
- `Papers.arxiv_2503_22518.totalProgenyProb_ge_exp_lower`: uniform exponential lower bound
  `a₀ * a₁ ^ (totalSize n) ≤ totalProgenyProb μ p n` for `n ≥ 1`.
- `Papers.arxiv_2503_22518.totalProgenyProb_pos_of_pos`: strict positivity `0 < P(T = n)`.
- `Papers.arxiv_2503_22518.tendsto_coord_div_totalSize`,
  `Papers.arxiv_2503_22518.eventually_one_le_of_sequenceAssumption`: asymptotic coordinate ratio
  and eventual positivity along sequences satisfying `SequenceAssumption`.

## Source correspondence

`mixing_in_multitype_bps.tex`:
- `\label{ass:sequence_assumption}` (lines 168–170): `tendsto_coord_div_totalSize`,
  `eventually_one_le_of_sequenceAssumption`.
- `\label{thm:main_theorem}` and Section 3.2–3.3 (lines 178–187, 314–375):
  `totalProgenyProb_le_one`, `totalProgenyProb_ge_exp_lower`, `totalProgenyProb_pos_of_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2503_22518

private lemma sum_weights_eq_one {m : ℕ} (p : StdSimplex ℝ (Fin m)) :
    ∑ i : Fin m, p.weights i = 1 := by
  have h := p.total
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h

/-- Uniform probability upper bound `P(T = n) ≤ 1` for every root distribution `p ∈ Δ_m`. -/
theorem totalProgenyProb_le_one {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (p : StdSimplex ℝ (Fin m)) (n : Fin m → ℕ) : totalProgenyProb μ p n ≤ 1 := by
  rw [totalProgenyProb_def]
  calc ∑ i : Fin m, p.weights i * totalProgenyProbAtRoot μ i n
      ≤ ∑ i : Fin m, p.weights i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by
          rw [totalProgenyProbAtRoot_def, branchingMeasure_def, measureReal_def]
          exact ENNReal.toReal_mono ENNReal.one_ne_top MeasureTheory.prob_le_one)
        (p.weights_nonneg i)
    _ = 1 := by simp [sum_weights_eq_one p]

private def NonnegCoeff {m : ℕ} (P : MvPowerSeries (Fin m) ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α P

private lemma nonnegCoeff_one {m : ℕ} : NonnegCoeff (1 : MvPowerSeries (Fin m) ℝ) := by
  classical
  intro α; rw [MvPowerSeries.coeff_one]; split_ifs <;> norm_num

private lemma nonnegCoeff_X {m : ℕ} (i : Fin m) :
    NonnegCoeff (MvPowerSeries.X i : MvPowerSeries (Fin m) ℝ) := by
  classical
  intro α; rw [MvPowerSeries.coeff_X]; split_ifs <;> norm_num

private lemma nonnegCoeff_mul {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (hQ : NonnegCoeff Q) : NonnegCoeff (P * Q) := fun α ↦ by
  rw [MvPowerSeries.coeff_mul]; exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hP uv.1) (hQ uv.2)

private lemma nonnegCoeff_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPowerSeries (Fin m) ℝ) (hP : ∀ i ∈ s, NonnegCoeff (P i)) :
    NonnegCoeff (∏ i ∈ s, P i) :=
  Finset.prod_induction P NonnegCoeff (fun _ _ ↦ nonnegCoeff_mul) nonnegCoeff_one hP

private lemma nonnegCoeff_pow {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (r : ℕ) : NonnegCoeff (P ^ r) := by
  induction r with
  | zero => exact nonnegCoeff_one
  | succ r ih => rw [pow_succ]; exact nonnegCoeff_mul ih hP

private lemma nonnegCoeff_pderiv {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (j : Fin m) : NonnegCoeff (MvPowerSeries.pderiv j P) := fun α ↦ by
  rw [MvPowerSeries.coeff_pderiv]; exact mul_nonneg (hP _) (by positivity)

private lemma nonnegCoeff_offspringPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    NonnegCoeff (offspringPGF μ i) := fun _ ↦ ENNReal.toReal_nonneg

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private def liftVert {m : ℕ} (σ : Equiv.Perm (Fin m)) : Fin (m + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun j ↦ (σ j).succ)

private lemma liftVert_injective {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Function.Injective (liftVert σ) := by
  intro x y
  revert y
  refine Fin.cases ?_ (fun i ↦ ?_) x
  · intro y h
    cases y using Fin.cases with
    | zero => rfl
    | succ j => exact absurd (congrArg Fin.val h) (by simp [liftVert])
  · intro y h
    cases y using Fin.cases with
    | zero => exact absurd (congrArg Fin.val h) (by simp [liftVert])
    | succ j =>
      simp only [liftVert, Fin.cases_succ] at h
      exact congrArg Fin.succ (σ.injective (Fin.succ_injective _ h))

private def rootedPath (m : ℕ) [NeZero m] (k₀ : Fin m) : Combinatorics.DirectedArborescence m :=
  let hm : 0 < m := NeZero.pos m
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ k₀
  let step : (Fin m → Fin (m + 1)) → Fin (m + 1) → Fin (m + 1) :=
    fun p v ↦ if hv : v.val = 0 then 0 else p ⟨v.val - 1, by omega⟩
  { parent := fun i ↦ liftVert σ ((Combinatorics.DirectedArborescence.path m).parent (σ.symm i))
    acyclic := fun i ↦ by
      have hstep_lift : ∀ v : Fin (m + 1),
          step (fun j ↦ liftVert σ ((Combinatorics.DirectedArborescence.path m).parent (σ.symm j)))
            (liftVert σ v) =
          liftVert σ (step (Combinatorics.DirectedArborescence.path m).parent v) := by
        intro v
        refine Fin.cases ?_ ?_ v
        · simp [step, liftVert]
        · intro j
          have hval : (liftVert σ j.succ).val = (σ j).val + 1 := rfl
          have hne : (liftVert σ j.succ).val ≠ 0 := by omega
          have hidx : (⟨(liftVert σ j.succ).val - 1, by omega⟩ : Fin m) = σ j :=
            Fin.ext (by simp [hval])
          dsimp only [step]
          rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hne), hidx, Equiv.symm_apply_apply]
          rfl
      have hiter_lift : ∀ (k : ℕ) (v : Fin (m + 1)),
          Nat.iterate
            (step fun j ↦
              liftVert σ ((Combinatorics.DirectedArborescence.path m).parent (σ.symm j)))
            k (liftVert σ v) =
          liftVert σ
            (Nat.iterate (step (Combinatorics.DirectedArborescence.path m).parent) k v) := by
        intro k
        induction k with
        | zero => intro v; rfl
        | succ k ih =>
          intro v
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep_lift, ih]
      obtain ⟨k, hk, h0⟩ := (Combinatorics.DirectedArborescence.path m).acyclic (σ.symm i)
      refine ⟨k, hk, ?_⟩
      have hv0 : liftVert σ ⟨(σ.symm i).val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        change (σ (σ.symm i)).succ = _
        rw [Equiv.apply_symm_apply]
        rfl
      rw [← hv0, hiter_lift, h0]
      rfl }

private lemma treeDerivative_rootedPath {m : ℕ} [NeZero m] (k₀ : Fin m)
    (f : Fin (m + 1) → MvPowerSeries (Fin m) ℝ) :
    let hm : 0 < m := NeZero.pos m
    let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ k₀
    Combinatorics.treeDerivative m (rootedPath m k₀).parent f =
      MvPowerSeries.pderiv k₀ (f 0) *
        (∏ r : Fin (m - 1),
          MvPowerSeries.pderiv (σ ⟨r.val + 1, by omega⟩) (f (σ ⟨r.val, by omega⟩).succ)) *
        f (σ ⟨m - 1, by omega⟩).succ := by
  intro hm σ
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let fib (v : Fin (m' + 2)) : Finset (Fin (m' + 1)) :=
    Finset.univ.filter fun i ↦ (rootedPath (m' + 1) k₀).parent i = v
  rw [Combinatorics.treeDerivative_def, Fin.prod_univ_succ]
  have hfib0 : fib 0 = {k₀} := by
    ext i
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have h0_eq : (0 : Fin (m' + 2)) = liftVert σ 0 := rfl
    change liftVert σ ((Combinatorics.DirectedArborescence.path (m' + 1)).parent (σ.symm i)) = 0 ↔ _
    rw [h0_eq, (liftVert_injective σ).eq_iff, Combinatorics.DirectedArborescence.path_parent,
      Fin.ext_iff, Fin.val_zero]
    constructor
    · intro hv
      have h0' : σ.symm i = ⟨0, hm⟩ := Fin.ext hv
      calc i = σ (σ.symm i) := (Equiv.apply_symm_apply σ i).symm
        _ = σ ⟨0, hm⟩ := congrArg σ h0'
        _ = k₀ := Equiv.swap_apply_left ⟨0, hm⟩ k₀
    · intro hik₀; subst hik₀
      exact congrArg Fin.val (Equiv.swap_apply_right ⟨0, hm⟩ i)
  have hprod_perm :
      (∏ j : Fin (m' + 1),
        (fib j.succ).toList.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) (f j.succ)) =
      ∏ u : Fin (m' + 1),
        (fib (σ u).succ).toList.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) (f (σ u).succ) :=
    (Equiv.prod_comp σ fun j ↦
      (fib j.succ).toList.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) (f j.succ)).symm
  have hfib_cast (r : Fin m') : fib (σ r.castSucc).succ = {σ ⟨r.val + 1, by omega⟩} := by
    ext i
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hs_eq : (σ r.castSucc).succ = liftVert σ (r.castSucc).succ := rfl
    change liftVert σ ((Combinatorics.DirectedArborescence.path (m' + 1)).parent (σ.symm i)) =
      (σ r.castSucc).succ ↔ _
    rw [hs_eq, (liftVert_injective σ).eq_iff, Combinatorics.DirectedArborescence.path_parent,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    exact ⟨fun hv ↦ (Equiv.symm_apply_eq σ).mp (Fin.ext hv), fun h ↦ by subst h; simp⟩
  have hfib_last : fib (σ (Fin.last m')).succ = ∅ := by
    ext i
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have hs_eq : (σ (Fin.last m')).succ = liftVert σ (Fin.last m').succ := rfl
    change ¬ liftVert σ ((Combinatorics.DirectedArborescence.path (m' + 1)).parent (σ.symm i)) =
      (σ (Fin.last m')).succ
    rw [hs_eq, (liftVert_injective σ).eq_iff, Combinatorics.DirectedArborescence.path_parent,
      Fin.ext_iff]
    simp only [Fin.val_succ, Fin.val_last]; omega
  change ((fib 0).toList.foldr _ _) * _ = _
  rw [hfib0, Finset.toList_singleton, hprod_perm, Fin.prod_univ_castSucc,
    hfib_last, Finset.toList_empty]
  simp only [List.foldr_cons, List.foldr_nil, ← mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [hfib_cast r, Finset.toList_singleton]
  rfl

private lemma coeff_treeDerivative_nonneg {m : ℕ} (T : Combinatorics.DirectedArborescence m)
    (f : Fin (m + 1) → MvPowerSeries (Fin m) ℝ) (hf : ∀ j, NonnegCoeff (f j)) :
    NonnegCoeff (Combinatorics.treeDerivative m T.parent f) := by
  rw [Combinatorics.treeDerivative_def]
  refine nonnegCoeff_prod Finset.univ _ fun j _ ↦ ?_
  induction (Finset.univ.filter fun i : Fin m ↦ T.parent i = j).toList with
  | nil => exact hf j
  | cons i l ih =>
    rw [List.foldr_cons]
    exact nonnegCoeff_pderiv ih i

private lemma coeff_prod_ge_of_const_and_unit {m : ℕ} {b₀ b₁ : ℝ}
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    ∀ (k K : ℕ), k ≤ K →
      ∀ (H : Fin (K + 1) → MvPowerSeries (Fin m) ℝ),
        (∀ t, NonnegCoeff (H t)) →
        (∀ t, b₀ ≤ MvPowerSeries.coeff 0 (H t)) →
        (∀ (t : Fin (K + 1)) (r : Fin m), b₁ ≤ MvPowerSeries.coeff (Finsupp.single r 1) (H t)) →
        ∀ β : Fin m →₀ ℕ, Finsupp.degree β = k →
          b₁ ^ k * b₀ ^ (K + 1 - k) ≤ MvPowerSeries.coeff β (∏ t : Fin (K + 1), H t)
  | 0, K, _, H, _, h0, _, β, hdeg => by
    have hβ0 : β = 0 := Finsupp.ext fun j ↦ by
      by_contra hj
      have hpos : 1 ≤ β j := Nat.one_le_iff_ne_zero.mpr hj
      have hle : β j ≤ Finsupp.degree β :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
      omega
    subst hβ0
    simp only [pow_zero, one_mul, Nat.sub_zero]
    have hconst : ∀ (r : ℕ) (G : Fin r → MvPowerSeries (Fin m) ℝ),
        MvPowerSeries.coeff 0 (∏ t : Fin r, G t) = ∏ t : Fin r, MvPowerSeries.coeff 0 (G t) := by
      intro r G; induction r with
      | zero => simp
      | succ r ih =>
        rw [Fin.prod_univ_succ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ih, Fin.prod_univ_succ]
    rw [hconst]
    have hprod : (∏ _ : Fin (K + 1), b₀) ≤ ∏ t : Fin (K + 1), MvPowerSeries.coeff 0 (H t) :=
      prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ ↦ hb₀) (fun t _ ↦ h0 t)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
  | k + 1, K, hkK, H, hnn, h0, h1, β, hdeg => by
    classical
    obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    have hβ_ne : β ≠ 0 := by rintro rfl; simp at hdeg
    obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp hβ_ne
    have hr1 : 1 ≤ β r := Nat.one_le_iff_ne_zero.mpr hr
    let β' : Fin m →₀ ℕ := β - Finsupp.single r 1
    have hsum_β : β' + Finsupp.single r 1 = β :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hr1)
    have hdeg' : Finsupp.degree β' = k := by
      have hd := congrArg Finsupp.degree hsum_β
      rw [map_add Finsupp.degree, Finsupp.degree_single] at hd; omega
    rw [Fin.prod_univ_castSucc, MvPowerSeries.coeff_mul]
    have hterm :
        MvPowerSeries.coeff β' (∏ t : Fin (K' + 1), H (Fin.castSucc t)) *
          MvPowerSeries.coeff (Finsupp.single r 1) (H (Fin.last (K' + 1))) ≤
        ∑ uv ∈ Finset.antidiagonal β,
          MvPowerSeries.coeff uv.1 (∏ t : Fin (K' + 1), H (Fin.castSucc t)) *
            MvPowerSeries.coeff uv.2 (H (Fin.last (K' + 1))) :=
      Finset.single_le_sum (a := (β', Finsupp.single r 1))
        (f := fun uv : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) ↦
          MvPowerSeries.coeff uv.1 (∏ t : Fin (K' + 1), H (Fin.castSucc t)) *
            MvPowerSeries.coeff uv.2 (H (Fin.last (K' + 1))))
        (fun uv _ ↦ mul_nonneg
          (nonnegCoeff_prod Finset.univ _ (fun t _ ↦ hnn (Fin.castSucc t)) _)
          (hnn (Fin.last (K' + 1)) _))
        (Finset.mem_antidiagonal.mpr hsum_β)
    have ih := coeff_prod_ge_of_const_and_unit hb₀ hb₁ k K' (by omega)
      (fun t ↦ H (Fin.castSucc t)) (fun t ↦ hnn (Fin.castSucc t)) (fun t ↦ h0 (Fin.castSucc t))
      (fun t j ↦ h1 (Fin.castSucc t) j) β' hdeg'
    have hmul := mul_le_mul ih (h1 (Fin.last (K' + 1)) r) hb₁
      (nonnegCoeff_prod Finset.univ _ (fun t _ ↦ hnn (Fin.castSucc t)) β')
    have hexp : K' + 1 + 1 - (k + 1) = K' + 1 - k := by omega
    rw [hexp, pow_succ, mul_right_comm (b₁ ^ k)]
    exact hmul.trans hterm

/-- **Uniform exponential lower bound on total progeny probabilities.** Whenever `m ≥ 1` and every
marginal offspring distribution assigns positive mass to `0` and `1`, there exist constants
`a₀ > 0` and `a₁ > 0` such that `a₀ * a₁ ^ (totalSize n) ≤ totalProgenyProb μ p n` for all
strictly positive count vectors `n : Fin m → ℕ`. -/
theorem totalProgenyProb_ge_exp_lower {m : ℕ} [NeZero m] {μ : Fin m → Fin m → PMF ℕ}
    (hpos : ∀ (i j : Fin m) (l : ℕ), l ≤ 1 → 0 < (μ i j l).toReal)
    (p : StdSimplex ℝ (Fin m)) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ ∀ n : Fin m → ℕ, (∀ i : Fin m, 1 ≤ n i) →
      a₀ * a₁ ^ (totalSize n) ≤ totalProgenyProb μ p n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (m' + 1), 0 < p.weights k₀ := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ k : Fin (m' + 1), p.weights k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (p.weights_nonneg k)
    have h1 := sum_weights_eq_one p; linarith
  let σ : Equiv.Perm (Fin (m' + 1)) := Equiv.swap 0 k₀
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun q : Fin (m' + 1) × Fin (m' + 1) ↦ (μ q.1 q.2 0).toReal)
  let c₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun q : Fin (m' + 1) × Fin (m' + 1) ↦ (μ q.1 q.2 1).toReal)
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hpos q.1 q.2 0 (by omega)
  have hc₁_pos : 0 < c₁ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hpos q.1 q.2 1 (by omega)
  let b₀ : ℝ := c₀ ^ (m' + 1)
  let b₁ : ℝ := min b₀ (c₀ ^ m' * c₁)
  have hb₀_pos : 0 < b₀ := pow_pos hc₀_pos (m' + 1)
  have hb₁_pos : 0 < b₁ := lt_min hb₀_pos (mul_pos (pow_pos hc₀_pos m') hc₁_pos)
  have hPGF_0 (i : Fin (m' + 1)) : b₀ ≤ MvPowerSeries.coeff 0 (offspringPGF μ i) := by
    rw [coeff_offspringPGF, offspringVecPMF_apply_toReal]
    have hprod : (∏ _ : Fin (m' + 1), c₀) ≤
        ∏ j : Fin (m' + 1), (μ i j ((0 : Fin (m' + 1) →₀ ℕ) j)).toReal :=
      prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ ↦ hc₀_pos.le) fun j _ ↦
        Finset.inf'_le (f := fun q : Fin (m' + 1) × Fin (m' + 1) ↦ (μ q.1 q.2 0).toReal)
          (Finset.mem_univ (i, j))
    simpa [b₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
  have hPGF_1 (i r : Fin (m' + 1)) :
      b₁ ≤ MvPowerSeries.coeff (Finsupp.single r 1) (offspringPGF μ i) := by
    refine (min_le_right _ _).trans ?_
    rw [coeff_offspringPGF, offspringVecPMF_apply_toReal,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [Finsupp.single_eq_same]
    have h_er : (∏ _ ∈ Finset.univ.erase r, c₀) ≤
        ∏ j ∈ Finset.univ.erase r, (μ i j ((Finsupp.single r 1) j)).toReal :=
      prod_le_prod_of_nonneg (Finset.univ.erase r) _ _ (fun _ _ ↦ hc₀_pos.le) fun j hj ↦ by
        have hjr : j ≠ r := Finset.ne_of_mem_erase hj
        simp only [Finsupp.single_apply, Ne.symm hjr, ↓reduceIte]
        exact Finset.inf'_le (f := fun q : Fin (m' + 1) × Fin (m' + 1) ↦ (μ q.1 q.2 0).toReal)
          (Finset.mem_univ (i, j))
    have hcard : (Finset.univ.erase r).card = m' := by simp
    simp only [Finset.prod_const, hcard] at h_er
    have hr1 : c₁ ≤ (μ i r 1).toReal :=
      Finset.inf'_le (f := fun q : Fin (m' + 1) × Fin (m' + 1) ↦ (μ q.1 q.2 1).toReal)
        (Finset.mem_univ (i, r))
    rw [mul_comm]
    exact mul_le_mul hr1 h_er (pow_nonneg hc₀_pos.le _) ENNReal.toReal_nonneg
  let a₀ : ℝ := p.weights k₀ * b₁ ^ m' * b₀ ^ (m' + 1)
  let a₁ : ℝ := min 1 b₁ * Real.exp (-((m' + 1 : ℕ) : ℝ))
  refine ⟨a₀, a₁, by positivity, by positivity, fun n hn ↦ ?_⟩
  let F : MvPowerSeries (Fin (m' + 1)) ℝ :=
    ∑ k : Fin (m' + 1), MvPowerSeries.C (p.weights k) * MvPowerSeries.X k
  let G : Fin (m' + 1) → MvPowerSeries (Fin (m' + 1)) ℝ := fun i ↦ offspringPGF μ i ^ (n i)
  let β : Fin (m' + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hF_nn : NonnegCoeff F := fun α ↦ by
    rw [map_sum]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [MvPowerSeries.coeff_C_mul]; exact mul_nonneg (p.weights_nonneg k) (nonnegCoeff_X k α)
  have hG_nn (i : Fin (m' + 1)) : NonnegCoeff (G i) :=
    nonnegCoeff_pow (nonnegCoeff_offspringPGF μ i) (n i)
  have hpath_le :
      MvPowerSeries.coeff β
        (Combinatorics.treeDerivative (m' + 1) (rootedPath (m' + 1) k₀).parent (Fin.cons F G)) ≤
      (∏ i : Fin (m' + 1), (n i : ℝ)) * totalProgenyProb μ p n := by
    rw [mul_totalProgenyProb_eq_sum_arborescence μ (fun i j ↦ hpos i j 0 (by omega)) p n hn,
      map_sum]
    exact Finset.single_le_sum
      (fun T _ ↦ coeff_treeDerivative_nonneg T (Fin.cons F G) (Fin.cases hF_nn hG_nn) β)
      (Finset.mem_univ (rootedPath (m' + 1) k₀))
  have hpdF : MvPowerSeries.pderiv k₀ F = MvPowerSeries.C (p.weights k₀) := by
    dsimp only [F]
    rw [map_sum, Finset.sum_eq_single k₀]
    · rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero, smul_eq_mul,
        MvPowerSeries.pderiv_X_self, mul_one]
    · intro k _ hkk₀
      rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero, smul_eq_mul,
        MvPowerSeries.pderiv_X_of_ne hkk₀, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
  have hpdG (r : Fin m') :
      let idx := σ r.castSucc; let dir := σ r.succ
      MvPowerSeries.pderiv dir (G idx) = MvPowerSeries.C (n idx : ℝ) *
        (offspringPGF μ idx ^ (n idx - 1) * MvPowerSeries.pderiv dir (offspringPGF μ idx)) := by
    intro idx dir
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hn idx; omega : n idx ≠ 0)
    dsimp only [G]; rw [hd, MvPowerSeries.pderiv_pow, ← map_natCast MvPowerSeries.C]; ring
  have htree := treeDerivative_rootedPath k₀ (Fin.cons F G)
  dsimp only at htree; simp only [Fin.cons_zero, Fin.cons_succ] at htree; rw [hpdF] at htree
  have htree' :
      Combinatorics.treeDerivative (m' + 1) (rootedPath (m' + 1) k₀).parent (Fin.cons F G) =
        MvPowerSeries.C (p.weights k₀) *
          (∏ r : Fin m', MvPowerSeries.C (n (σ r.castSucc) : ℝ) *
            (offspringPGF μ (σ r.castSucc) ^ (n (σ r.castSucc) - 1) *
              MvPowerSeries.pderiv (σ r.succ) (offspringPGF μ (σ r.castSucc)))) *
          offspringPGF μ (σ (Fin.last m')) ^ (n (σ (Fin.last m'))) := by
    rw [htree]; congr 2; exact Finset.prod_congr rfl fun r _ ↦ hpdG r
  let K : ℕ := totalSize n - (m' + 1)
  have hK_eq : (∑ r : Fin m', (n (σ r.castSucc) - 1)) + n (σ (Fin.last m')) = K + 1 := by
    have hsum_all : (∑ r : Fin m', n (σ r.castSucc)) + n (σ (Fin.last m')) = totalSize n := by
      have hbi : ∑ j : Fin (m' + 1), n (σ j) = totalSize n :=
        (Equiv.sum_comp σ n).trans (totalSize_def n).symm
      rw [← hbi, Fin.sum_univ_castSucc]
    have hsub_sum : (∑ r : Fin m', (n (σ r.castSucc) - 1)) + m' =
        ∑ r : Fin m', n (σ r.castSucc) := by
      calc (∑ r : Fin m', (n (σ r.castSucc) - 1)) + m'
          = ∑ r : Fin m', ((n (σ r.castSucc) - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
        _ = _ := Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hn _)
    have htot_ge : m' + 1 ≤ totalSize n := by
      rw [totalSize_def]
      calc m' + 1 = ∑ _ : Fin (m' + 1), 1 := by simp
        _ ≤ ∑ i : Fin (m' + 1), n i := Finset.sum_le_sum fun i _ ↦ hn i
    omega
  have hdeg_β : Finsupp.degree β = K := by
    dsimp only [K]; rw [Finsupp.degree_apply, totalSize_def]
    have hsum_β : (∑ i : Fin (m' + 1), β i) + (m' + 1) = ∑ i : Fin (m' + 1), n i := by
      calc (∑ i : Fin (m' + 1), β i) + (m' + 1)
          = ∑ i : Fin (m' + 1), (β i + 1) := by rw [Finset.sum_add_distrib]; simp
        _ = ∑ i : Fin (m' + 1), n i := Finset.sum_congr rfl fun i _ ↦ by
            simp only [β, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
            exact Nat.sub_add_cancel (hn i)
    have hfin : ∑ i ∈ β.support, β i = ∑ i : Fin (m' + 1), β i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
    exact hfin.trans (Nat.eq_sub_of_add_eq hsum_β)
  have hprod_ge : b₁ ^ K * b₀ ^ (m' + 1) ≤
      MvPowerSeries.coeff β
        ((∏ r : Fin m', offspringPGF μ (σ r.castSucc) ^ (n (σ r.castSucc) - 1)) *
          offspringPGF μ (σ (Fin.last m')) ^ (n (σ (Fin.last m')))) := by
    let cVec : Fin (m' + 1) → ℕ :=
      Fin.lastCases (n (σ (Fin.last m'))) (fun r : Fin m' ↦ n (σ r.castSucc) - 1)
    let fVec : Fin (m' + 1) → MvPowerSeries (Fin (m' + 1)) ℝ :=
      Fin.lastCases (offspringPGF μ (σ (Fin.last m')))
        (fun r : Fin m' ↦ offspringPGF μ (σ r.castSucc))
    have hcard : Fintype.card (Σ j : Fin (m' + 1), Fin (cVec j)) = K + 1 := by
      rw [Fintype.card_sigma, Fin.sum_univ_castSucc]; simpa [cVec] using hK_eq
    let e : Fin (K + 1) ≃ Σ j : Fin (m' + 1), Fin (cVec j) :=
      Fintype.equivOfCardEq (by simp [hcard])
    have hprod_eq : (∏ r : Fin m', offspringPGF μ (σ r.castSucc) ^ (n (σ r.castSucc) - 1)) *
          offspringPGF μ (σ (Fin.last m')) ^ (n (σ (Fin.last m'))) =
        ∏ t : Fin (K + 1), fVec (e t).1 := by
      rw [Fintype.prod_equiv e _
          (fun q : Σ j : Fin (m' + 1), Fin (cVec j) ↦ fVec q.1) (fun _ ↦ rfl),
        Fintype.prod_sigma, Fin.prod_univ_castSucc]
      simp [fVec, cVec]
    rw [hprod_eq]
    have hbound := coeff_prod_ge_of_const_and_unit hb₀_pos.le hb₁_pos.le K K le_rfl
      (fun t ↦ fVec (e t).1)
      (fun t ↦ by refine Fin.lastCases ?_ (fun r ↦ ?_) (e t).1 <;>
        simpa [fVec] using nonnegCoeff_offspringPGF μ _)
      (fun t ↦ by refine Fin.lastCases ?_ (fun r ↦ ?_) (e t).1 <;> simpa [fVec] using hPGF_0 _)
      (fun t r ↦ by refine Fin.lastCases ?_ (fun r' ↦ ?_) (e t).1 <;>
        simpa [fVec] using hPGF_1 _ r)
      β hdeg_β
    have hsub : K + 1 - K = 1 := by omega
    rw [hsub, pow_one] at hbound
    have hb₀_le_pow : b₀ ^ (m' + 1) ≤ b₀ := by
      have hc₀_le1 : c₀ ≤ 1 :=
        (Finset.inf'_le (f := fun q : Fin (m' + 1) × Fin (m' + 1) ↦ (μ q.1 q.2 0).toReal)
          (Finset.mem_univ (k₀, k₀))).trans
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (μ k₀ k₀) 0))
      exact pow_le_of_le_one hb₀_pos.le (pow_le_one₀ hc₀_pos.le hc₀_le1) (by omega)
    exact (mul_le_mul_of_nonneg_left hb₀_le_pow (pow_nonneg hb₁_pos.le K)).trans hbound
  have htree_coeff_ge :
      a₀ * b₁ ^ K ≤
      MvPowerSeries.coeff β
        (Combinatorics.treeDerivative (m' + 1) (rootedPath (m' + 1) k₀).parent (Fin.cons F G)) := by
    dsimp only [a₀]
    rw [htree', mul_assoc (MvPowerSeries.C (p.weights k₀)), MvPowerSeries.coeff_C_mul]
    simp only [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hk₀.le
    have hrearr :
        (∏ r : Fin m', MvPowerSeries.C (n (σ r.castSucc) : ℝ) *
            (offspringPGF μ (σ r.castSucc) ^ (n (σ r.castSucc) - 1) *
              MvPowerSeries.pderiv (σ r.succ) (offspringPGF μ (σ r.castSucc)))) *
          offspringPGF μ (σ (Fin.last m')) ^ (n (σ (Fin.last m'))) =
        ((∏ r : Fin m', MvPowerSeries.C (n (σ r.castSucc) : ℝ)) *
          ∏ r : Fin m', MvPowerSeries.pderiv (σ r.succ) (offspringPGF μ (σ r.castSucc))) *
        ((∏ r : Fin m', offspringPGF μ (σ r.castSucc) ^ (n (σ r.castSucc) - 1)) *
          offspringPGF μ (σ (Fin.last m')) ^ (n (σ (Fin.last m')))) := by
      simp_rw [Finset.prod_mul_distrib]; ring
    rw [hrearr, MvPowerSeries.coeff_mul]
    have hnn1 : NonnegCoeff
        ((∏ r : Fin m', MvPowerSeries.C (n (σ r.castSucc) : ℝ)) *
          ∏ r : Fin m', MvPowerSeries.pderiv (σ r.succ) (offspringPGF μ (σ r.castSucc))) :=
      nonnegCoeff_mul
        (nonnegCoeff_prod Finset.univ _ fun r _ α ↦ by
          rw [MvPowerSeries.coeff_C]; split_ifs <;> positivity)
        (nonnegCoeff_prod Finset.univ _ fun r _ ↦
          nonnegCoeff_pderiv (nonnegCoeff_offspringPGF μ _) _)
    have hnn2 : NonnegCoeff
        ((∏ r : Fin m', offspringPGF μ (σ r.castSucc) ^ (n (σ r.castSucc) - 1)) *
          offspringPGF μ (σ (Fin.last m')) ^ (n (σ (Fin.last m')))) :=
      nonnegCoeff_mul
        (nonnegCoeff_prod Finset.univ _ fun r _ ↦ nonnegCoeff_pow (nonnegCoeff_offspringPGF μ _) _)
        (nonnegCoeff_pow (nonnegCoeff_offspringPGF μ _) _)
    have h0_term := Finset.single_le_sum (a := (0, β))
      (fun uv _ ↦ mul_nonneg (hnn1 uv.1) (hnn2 uv.2)) (Finset.mem_antidiagonal.mpr (zero_add β))
    have hcoeff0_ge : b₁ ^ m' ≤
        MvPowerSeries.coeff 0
          ((∏ r : Fin m', MvPowerSeries.C (n (σ r.castSucc) : ℝ)) *
            ∏ r : Fin m', MvPowerSeries.pderiv (σ r.succ) (offspringPGF μ (σ r.castSucc))) := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, ← map_prod,
        MvPowerSeries.constantCoeff_C, map_prod]
      have h1_le : (∏ _ : Fin m', (1 : ℝ)) ≤ ∏ r : Fin m', (n (σ r.castSucc) : ℝ) :=
        prod_le_prod_of_nonneg Finset.univ _ _
          (fun _ _ ↦ zero_le_one) (fun r _ ↦ Nat.one_le_cast.mpr (hn _))
      simp only [Finset.prod_const, one_pow] at h1_le
      have hb₁_le : (∏ _ : Fin m', b₁) ≤ ∏ r : Fin m',
          MvPowerSeries.constantCoeff
            (MvPowerSeries.pderiv (σ r.succ) (offspringPGF μ (σ r.castSucc))) := by
        refine prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ ↦ hb₁_pos.le) fun r _ ↦ ?_
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
        simpa using hPGF_1 (σ r.castSucc) (σ r.succ)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb₁_le
      simpa using mul_le_mul h1_le hb₁_le (pow_nonneg hb₁_pos.le _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    calc b₁ ^ m' * (b₀ ^ (m' + 1) * b₁ ^ K)
        = b₁ ^ m' * (b₁ ^ K * b₀ ^ (m' + 1)) := by ring
      _ ≤ _ := (mul_le_mul hcoeff0_ge hprod_ge
          (mul_nonneg (pow_nonneg hb₁_pos.le K) (pow_nonneg hb₀_pos.le _)) (hnn1 0)).trans h0_term
  have hprod_n_le :
      (∏ i : Fin (m' + 1), (n i : ℝ)) ≤ Real.exp (((m' + 1 : ℕ) : ℝ) * (totalSize n : ℝ)) := by
    have hle_tot : (∏ i : Fin (m' + 1), (n i : ℝ)) ≤ ∏ _ : Fin (m' + 1), (totalSize n : ℝ) :=
      prod_le_prod_of_nonneg Finset.univ _ _
        (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ Nat.cast_le.mpr (le_totalSize n i))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle_tot
    have hlin : (totalSize n : ℝ) ≤ Real.exp (totalSize n : ℝ) := by
      linarith [Real.add_one_le_exp (totalSize n : ℝ)]
    calc (∏ i : Fin (m' + 1), (n i : ℝ)) ≤ (totalSize n : ℝ) ^ (m' + 1) := hle_tot
      _ ≤ Real.exp (totalSize n : ℝ) ^ (m' + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hlin _
      _ = Real.exp (((m' + 1 : ℕ) : ℝ) * (totalSize n : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
  have hb₁_pow : (min 1 b₁) ^ (totalSize n) ≤ b₁ ^ K := by
    have hmin_pos : 0 ≤ min 1 b₁ := le_min zero_le_one hb₁_pos.le
    calc (min 1 b₁) ^ (totalSize n) ≤ (min 1 b₁) ^ K :=
          pow_le_pow_of_le_one hmin_pos (min_le_left _ _) (Nat.sub_le _ _)
      _ ≤ b₁ ^ K := pow_le_pow_left₀ hmin_pos (min_le_right _ _) K
  have hdiv :
      (a₀ * (min 1 b₁) ^ (totalSize n)) / Real.exp (((m' + 1 : ℕ) : ℝ) * (totalSize n : ℝ)) ≤
        totalProgenyProb μ p n :=
    (div_le_iff₀ (Real.exp_pos _)).mpr
      ((mul_le_mul_of_nonneg_left hb₁_pow (by positivity : 0 ≤ a₀)).trans
        ((htree_coeff_ge.trans hpath_le).trans
          ((mul_le_mul_of_nonneg_right hprod_n_le (totalProgenyProb_nonneg μ p n)).trans_eq
            (mul_comm _ _))))
  have hexp_eq : ((totalSize n : ℝ) * -((m' + 1 : ℕ) : ℝ)) =
      -(((m' + 1 : ℕ) : ℝ) * (totalSize n : ℝ)) := by ring
  calc a₀ * a₁ ^ (totalSize n)
      = (a₀ * (min 1 b₁) ^ (totalSize n)) /
          Real.exp (((m' + 1 : ℕ) : ℝ) * (totalSize n : ℝ)) := by
        dsimp only [a₁]
        rw [mul_pow, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul, hexp_eq]; ring
    _ ≤ totalProgenyProb μ p n := hdiv

/-- **Strict positivity of total progeny probability.** When `m ≥ 1`, every marginal offspring
distribution assigns positive probability to `0` and `1`, and `n i ≥ 1` for all `i : Fin m`, the
total progeny probability `P(T = n)` is strictly positive. -/
theorem totalProgenyProb_pos_of_pos {m : ℕ} [NeZero m] {μ : Fin m → Fin m → PMF ℕ}
    (hpos : ∀ (i j : Fin m) (l : ℕ), l ≤ 1 → 0 < (μ i j l).toReal)
    (p : StdSimplex ℝ (Fin m)) (n : Fin m → ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    0 < totalProgenyProb μ p n := by
  obtain ⟨a₀, a₁, ha₀, ha₁, hle⟩ := totalProgenyProb_ge_exp_lower hpos p
  exact lt_of_lt_of_le (mul_pos ha₀ (pow_pos ha₁ _)) (hle n hn)

/-- **Coordinate proportion convergence.** Along any sequence `(nSeq N)` satisfying
`SequenceAssumption nSeq ρ`, each coordinate ratio `n_{N, i} / |n_N|` converges to `ρ_i`. -/
theorem tendsto_coord_div_totalSize {m : ℕ} {nSeq : ℕ → (Fin m → ℕ)}
    {ρ : StdSimplex ℝ (Fin m)} (hnSeq : SequenceAssumption nSeq ρ) (i : Fin m) :
    Tendsto (fun N : ℕ ↦ (nSeq N i : ℝ) / (totalSize (nSeq N) : ℝ)) atTop (𝓝 (ρ.weights i)) := by
  have htot_top : Tendsto (fun N : ℕ ↦ (totalSize (nSeq N) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnSeq.1
  obtain ⟨C, _, hC⟩ := hnSeq.2
  have hdiv_zero : Tendsto (fun N : ℕ ↦ C / Real.sqrt (totalSize (nSeq N) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp htot_top)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hdiv_zero
  filter_upwards [htot_top.eventually_gt_atTop 0] with N hN_pos
  have hcoord_le : ‖(nSeq N i : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights i‖ ≤
      C * Real.sqrt (totalSize (nSeq N) : ℝ) :=
    (PiLp.norm_apply_le ((WithLp.equiv 2 (Fin m → ℝ)).symm
      (fun j ↦ (nSeq N j : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights j)) i).trans (hC N)
  have hrew : (nSeq N i : ℝ) / (totalSize (nSeq N) : ℝ) - ρ.weights i =
      ((nSeq N i : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights i) / (totalSize (nSeq N) : ℝ) := by
    field_simp [hN_pos.ne']
  rw [norm_norm, hrew, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
  calc |(nSeq N i : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights i|
      = ‖(nSeq N i : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights i‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * Real.sqrt (totalSize (nSeq N) : ℝ) := hcoord_le
    _ = (C / Real.sqrt (totalSize (nSeq N) : ℝ)) *
          (Real.sqrt (totalSize (nSeq N) : ℝ) * Real.sqrt (totalSize (nSeq N) : ℝ)) := by
        field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
    _ = (C / Real.sqrt (totalSize (nSeq N) : ℝ)) * (totalSize (nSeq N) : ℝ) := by
        rw [Real.mul_self_sqrt hN_pos.le]

/-- **Eventual positivity of all coordinates.** Under `SequenceAssumption nSeq ρ` with
`∀ i, 0 < ρ.weights i`, eventually every coordinate `nSeq N i` satisfies `1 ≤ nSeq N i`. -/
theorem eventually_one_le_of_sequenceAssumption {m : ℕ} {nSeq : ℕ → (Fin m → ℕ)}
    {ρ : StdSimplex ℝ (Fin m)} (hρ_pos : ∀ i : Fin m, 0 < ρ.weights i)
    (hnSeq : SequenceAssumption nSeq ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin m, 1 ≤ nSeq N i := by
  refine eventually_all.mpr fun i ↦ ?_
  have htot_top : Tendsto (fun N : ℕ ↦ (totalSize (nSeq N) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnSeq.1
  filter_upwards [htot_top.eventually_gt_atTop 0,
    (tendsto_coord_div_totalSize hnSeq i).eventually
      (eventually_gt_nhds (half_lt_self (hρ_pos i)))] with N htot hdiv
  have hnum_pos : 0 < (nSeq N i : ℝ) := (div_pos_iff_of_pos_right htot).mp (by linarith [hρ_pos i])
  exact Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hnum_pos.ne')

end Papers.arxiv_2503_22518
