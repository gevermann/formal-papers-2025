module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01152.PathDecomposition

import Mathlib.Tactic.Ring

/-!
# Master Functional Equation for Ascent-Weighted Lattice Paths

This module formalizes Section 2's Master Theorem for ascent-weighted
nonnegative lattice paths from Jun Yan's *Lattice paths enumerations weighted by ascent lengths*
(`arXiv:2501.01152`):

- **`master_functional_equation_ring`** (over an arbitrary commutative ring `R` and arbitrary index
  types `I`, `J`, `K`) and **`master_functional_equation`** (specialized to `ℂ`) prove
  $$P(x) = F(U(x, W(x)P(x)))\bigl(1 + P(x) V(x, W(x)P(x))\bigr)$$
  by partitioning each nonnegative path in `allowedPathFinset` according to its maximal leading
  `stepSetU`-prefix (`splitLeadingU`) and whether the remaining suffix is empty, starts with a
  `stepSetW` down-step, or starts with a `stepSetV` non-weighted step.

Counterexamples witnessing the necessity of the Erratum 1 hypotheses live in
`Papers.arxiv_2501_01152.MasterCounterexamples`.

## Main declarations

- `Papers.arxiv_2501_01152.master_functional_equation_ring`: the master functional equation over
  any commutative ring `R`.
- `Papers.arxiv_2501_01152.master_functional_equation`: the master functional equation over `ℂ`.

## Source correspondence

- `main.tex`, Section 2, `\label{thm:master}` (lines 76–99):
  `master_functional_equation_ring`, `master_functional_equation`.

## Formalization Notes

- **Erratum 1**: In `main.tex` (lines 60 and 76–79), the step sets
  $\mathcal{U}, \mathcal{V}, \mathcal{W}$ are defined as sets while $U(x,y), V(x,y), W(x)$ sum over
  index sets $I, J, K$. `master_functional_equation_ring` and `master_functional_equation` include
  the sharp hypotheses `Function.Injective fun i ↦ (rU i, sU i)`,
  `Function.Injective fun j ↦ (rV j, sV j)`, `Function.Injective rW`, and
  `Disjoint (stepSetU rU sU) (stepSetV rV sV)`.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

section MasterTheorem

private lemma coeff_mul_eq_of_forall_coeff_le {R : Type*} [CommRing R] {f₁ g₁ f₂ g₂ : R⟦X⟧}
    {n : ℕ} (h₁ : ∀ m ≤ n, PowerSeries.coeff m f₁ = PowerSeries.coeff m g₁)
    (h₂ : ∀ m ≤ n, PowerSeries.coeff m f₂ = PowerSeries.coeff m g₂) :
    ∀ m ≤ n, PowerSeries.coeff m (f₁ * f₂) = PowerSeries.coeff m (g₁ * g₂) := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
  rw [h₁ ab.1 (by omega), h₂ ab.2 (by omega)]

private lemma coeff_pow_eq_of_forall_coeff_le {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g) (ℓ : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m (f ^ ℓ) = PowerSeries.coeff m (g ^ ℓ) := by
  induction ℓ with
  | zero => intro m _; simp
  | succ ℓ ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    rw [ih ab.1 (by omega), h ab.2 (by omega)]

private lemma coeff_subst_eq_trunc {R : Type*} [CommRing R] (F : R⟦X⟧) {u uT : R⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 0) {n : ℕ}
    (hu : ∀ m ≤ n, PowerSeries.coeff m u = PowerSeries.coeff m uT) :
    ∀ m ≤ n, PowerSeries.coeff m (F.subst u) =
      PowerSeries.coeff m
        (∑ ℓ ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff ℓ F) * uT ^ ℓ) := by
  intro m hm
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hu0), map_sum]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, smul_eq_mul, coeff_pow_eq_of_forall_coeff_le hu ℓ m hm]
  · intro ℓ hℓ
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hℓ ⊢
    by_contra hge
    have hlt : (m : ℕ∞) < (u ^ ℓ).order :=
      (Nat.cast_lt.mpr (by omega : m < ℓ)).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero ℓ hu0)
    rw [PowerSeries.coeff_of_lt_order m hlt, smul_zero] at hℓ
    exact hℓ rfl

private lemma sum_filter_splitLeadingU_cons_eq {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (f : ℕ+ → R) (n : ℕ) (T_set : Set (ℤ × ℤ))
    (hT_sub : T_set ⊆ allowedStepSet rU sU rV sV rW)
    (hT_disj : Disjoint (stepSetU rU sU) T_set)
    (L_set : Finset (List (ℤ × ℤ)))
    (hL_sub : L_set ⊆ uPathsUpTo rU sU n)
    (mid : List (ℤ × ℤ) → Finset (ℤ × ℤ))
    (hmid_mem : ∀ L ∈ L_set, ∀ s ∈ mid L,
      s ∈ T_set ∧ 0 ≤ (pathEnd (0, 0) L).1 + s.1 ∧
        (pathEnd (0, 0) L).1 + s.1 ≤ (n : ℤ) ∧ 0 ≤ (pathEnd (0, 0) L).2 + s.2)
    (hQ_mem : ∀ Q ∈ allowedPathFinset rU sU rV sV rW n, ∀ L s B,
      splitLeadingU (stepSetU rU sU) Q = (L, s :: B) → s ∈ T_set →
      L ∈ L_set ∧ s ∈ mid L)
    [DecidablePred
      (fun Q ↦ ∃ s B, (splitLeadingU (stepSetU rU sU) Q).2 = s :: B ∧ s ∈ T_set)] :
    (∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
        (fun Q ↦ ∃ s B, (splitLeadingU (stepSetU rU sU) Q).2 = s :: B ∧ s ∈ T_set),
      ((ascentLengths (stepSetU rU sU) Q).map f).prod) =
      ∑ L ∈ L_set, ∑ s ∈ mid L,
        ∑ B ∈ nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW
          ((pathEnd (0, 0) L).2 + s.2).toNat (n - ((pathEnd (0, 0) L).1 + s.1).toNat)),
          stepWeight f L.length * ((ascentLengths (stepSetU rU sU) B).map f).prod := by
  classical
  let S_sig := L_set.sigma fun L ↦ (mid L).sigma fun s ↦
    nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW
      ((pathEnd (0, 0) L).2 + s.2).toNat (n - ((pathEnd (0, 0) L).1 + s.1).toNat))
  have hsig :
      (∑ L ∈ L_set, ∑ s ∈ mid L,
        ∑ B ∈ nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW
          ((pathEnd (0, 0) L).2 + s.2).toNat (n - ((pathEnd (0, 0) L).1 + s.1).toNat)),
          stepWeight f L.length * ((ascentLengths (stepSetU rU sU) B).map f).prod) =
      ∑ x ∈ S_sig,
        stepWeight f x.1.length * ((ascentLengths (stepSetU rU sU) x.2.2).map f).prod := by
    simp only [S_sig, Finset.sum_sigma']
  rw [hsig]
  symm
  refine Finset.sum_bij (fun x _ ↦ x.1 ++ x.2.1 :: x.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨L, s, B⟩ hx
    simp only [S_sig, Finset.mem_sigma, mem_nonnegLatticePathFinset_iff] at hx
    rcases hx with ⟨hL_mem, hs_mid, hB⟩
    have hL := hL_sub hL_mem
    have hLU : ∀ t ∈ L, t ∈ stepSetU rU sU := fun t ht ↦
      ((mem_uPathsUpTo rU sU n L).mp hL).2 t ht |>.1
    obtain ⟨hx0, hy0, _⟩ := pathEnd_coord_nonneg_of_U hLU
    obtain ⟨hsT, hx1_nonneg, hx1_le, hy1_nonneg⟩ := hmid_mem L hL_mem s hs_mid
    have hL_path := isNonnegLatticePath_of_uPathsUpTo rV sV rW hL
    have hy_eq :
        ((pathEnd (0, 0) L).2.toNat : ℤ) + s.2 = (((pathEnd (0, 0) L).2 + s.2).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hy1_nonneg]
    have hQ_path := isNonnegLatticePath_append_cons hL_path (hT_sub hsT)
      hy_eq (Int.natCast_nonneg _) hB
    have hsum :
        ((pathEnd (0, 0) L).1.toNat : ℤ) + s.1 +
          ((n - ((pathEnd (0, 0) L).1 + s.1).toNat : ℕ) : ℤ) = (n : ℤ) := by
      rw [Int.toNat_of_nonneg hx0, Nat.cast_sub (by omega), Int.toNat_of_nonneg hx1_nonneg]
      omega
    rw [hsum] at hQ_path
    have hsp := splitLeadingU_eq_of rfl hLU (Or.inr ⟨s, B, rfl, Set.disjoint_right.mp hT_disj hsT⟩)
    exact Finset.mem_filter.mpr
      ⟨mem_allowedPathFinset_iff.mpr hQ_path, s, B, by rw [hsp], hsT⟩
  · rintro ⟨L₁, s₁, B₁⟩ hx₁ ⟨L₂, s₂, B₂⟩ hx₂ heq
    simp only [S_sig, Finset.mem_sigma] at hx₁ hx₂
    have hsp : ∀ {L : List (ℤ × ℤ)} (B : List (ℤ × ℤ)) {s : ℤ × ℤ},
        L ∈ L_set → s ∈ mid L →
        splitLeadingU (stepSetU rU sU) (L ++ s :: B) = (L, s :: B) := fun {L} B {s} hL hs ↦
      splitLeadingU_eq_of rfl (fun t ht ↦ ((mem_uPathsUpTo rU sU n L).mp (hL_sub hL)).2 t ht |>.1)
        (Or.inr ⟨s, B, rfl, Set.disjoint_right.mp hT_disj (hmid_mem L hL s hs).1⟩)
    have hsp1 := hsp B₁ hx₁.1 hx₁.2.1
    have hsp2 := hsp B₂ hx₂.1 hx₂.2.1
    rw [heq, hsp2] at hsp1
    simp only [Prod.mk.injEq, List.cons.injEq] at hsp1
    rcases hsp1 with ⟨rfl, rfl, rfl⟩
    rfl
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    rcases hQ with ⟨hQ_fin, s, B, hT, hsT⟩
    have hQ := mem_allowedPathFinset_iff.mp hQ_fin
    set L := (splitLeadingU (stepSetU rU sU) Q).1
    have hsp : splitLeadingU (stepSetU rU sU) Q = (L, s :: B) := Prod.ext rfl hT
    have hQ_eq : Q = L ++ s :: B :=
      (splitLeadingU_append (stepSetU rU sU) Q).symm.trans (by rw [hT])
    obtain ⟨hL_mem, hs_mid⟩ := hQ_mem Q hQ_fin L s B hsp hsT
    obtain ⟨_, hx1_nonneg, _, hy1_nonneg⟩ := hmid_mem L hL_mem s hs_mid
    obtain ⟨_, _, hB_path⟩ := tail_isNonnegLatticePath_of_append_cons rU sU rV sV rW
      hQ hQ_eq rfl hx1_nonneg hy1_nonneg
    refine ⟨⟨L, s, B⟩, ?_, hQ_eq.symm⟩
    simp only [S_sig, Finset.mem_sigma, mem_nonnegLatticePathFinset_iff]
    exact ⟨hL_mem, hs_mid, hB_path⟩
  · rintro ⟨L, s, B⟩ hx
    simp only [S_sig, Finset.mem_sigma] at hx
    have hLU : ∀ t ∈ L, t ∈ stepSetU rU sU := fun t ht ↦
      ((mem_uPathsUpTo rU sU n L).mp (hL_sub hx.1)).2 t ht |>.1
    have hs_not_U : s ∉ stepSetU rU sU :=
      Set.disjoint_right.mp hT_disj (hmid_mem L hx.1 s hx.2.1).1
    rw [ascentLengths_append_cons_false L hs_not_U B, List.map_append, List.prod_append,
      prod_map_ascentLengths_all_U f hLU]

private lemma coeff_case_one_nil_eq {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (f : ℕ+ → R) (y₀ : R⟦X⟧) (n : ℕ)
    [DecidablePred (fun Q ↦ (splitLeadingU (stepSetU rU sU) Q).2 = [])] :
    (∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
        (fun Q ↦ (splitLeadingU (stepSetU rU sU) Q).2 = []),
      ((ascentLengths (stepSetU rU sU) Q).map f).prod) =
      ∑ L ∈ (uPathsUpTo rU sU n).filter (fun L ↦ (pathEnd (0, 0) L).2.toNat = 0),
        stepWeight f L.length *
          (if (pathEnd (0, 0) L).1.toNat ≤ n then
            PowerSeries.coeff (n - (pathEnd (0, 0) L).1.toNat)
              (y₀ ^ (pathEnd (0, 0) L).2.toNat)
          else 0) := by
  classical
  have hPnil :
      (allowedPathFinset rU sU rV sV rW n).filter
        (fun Q ↦ (splitLeadingU (stepSetU rU sU) Q).2 = []) =
      (uPathsUpTo rU sU n).filter
        (fun L ↦ (pathEnd (0, 0) L).1.toNat = n ∧ (pathEnd (0, 0) L).2.toNat = 0) := by
    ext Q; simp only [Finset.mem_filter, mem_allowedPathFinset_iff]
    constructor
    · intro ⟨hQ, hT⟩
      have hQL : Q = (splitLeadingU (stepSetU rU sU) Q).1 := by
        have := splitLeadingU_append (stepSetU rU sU) Q
        rw [hT, List.append_nil] at this; exact this.symm
      have hQU : ∀ s ∈ Q, s ∈ stepSetU rU sU := fun s hs ↦ by
        rw [hQL] at hs; exact splitLeadingU_fst_mem _ Q s hs
      have hend := hQ.pathEnd_eq
      refine ⟨mem_uPathsUpTo_of_end_le hQU (by rw [hend])
        (by rw [hend]; exact Int.natCast_nonneg n), ?_, ?_⟩ <;> [rw [hend]; rw [hend]] <;> simp
    · intro ⟨hL, hx, hy⟩
      have hLU : ∀ s ∈ Q, s ∈ stepSetU rU sU := fun s hs ↦
        ((mem_uPathsUpTo rU sU n Q).mp hL).2 s hs |>.1
      have hpath := isNonnegLatticePath_of_uPathsUpTo rV sV rW hL
      rw [hx, hy, Nat.cast_zero] at hpath
      exact ⟨hpath,
        congrArg Prod.snd (splitLeadingU_eq_of (List.append_nil Q).symm hLU (Or.inl rfl))⟩
  symm; rw [hPnil, ← Finset.sum_filter_add_sum_filter_not
    (s := (uPathsUpTo rU sU n).filter (fun L ↦ (pathEnd (0, 0) L).2.toNat = 0))
    (p := fun L ↦ (pathEnd (0, 0) L).1.toNat = n)]
  have h0 :
      ∑ L ∈ ((uPathsUpTo rU sU n).filter (fun L ↦ (pathEnd (0, 0) L).2.toNat = 0)).filter
          (fun L ↦ (pathEnd (0, 0) L).1.toNat ≠ n),
        stepWeight f L.length *
          (if (pathEnd (0, 0) L).1.toNat ≤ n then
            PowerSeries.coeff (n - (pathEnd (0, 0) L).1.toNat) (y₀ ^ (pathEnd (0, 0) L).2.toNat)
          else 0) = 0 := by
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    simp only [Finset.mem_filter] at hL; rw [hL.1.2, pow_zero]
    split_ifs with hle
    · simp [PowerSeries.coeff_one, show n - (pathEnd (0, 0) L).1.toNat ≠ 0 by omega]
    · simp
  rw [h0, add_zero, Finset.filter_filter]
  refine Finset.sum_congr (by ext L; simp only [Finset.mem_filter]; tauto) fun L hL ↦ ?_
  simp only [Finset.mem_filter] at hL
  have hLU : ∀ s ∈ L, s ∈ stepSetU rU sU := fun s hs ↦
    ((mem_uPathsUpTo rU sU n L).mp hL.1).2 s hs |>.1
  rw [prod_map_ascentLengths_all_U f hLU, hL.2.1, hL.2.2, pow_zero,
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self, PowerSeries.coeff_one]; simp

private lemma coeff_case_one_eq {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjU : Function.Injective fun i ↦ (rU i, sU i))
    (hinjW : Function.Injective rW) (f : ℕ+ → R) (n : ℕ)
    [DecidablePred (fun Q ↦ (splitLeadingU (stepSetU rU sU) Q).2 = [])]
    [DecidablePred
      (fun Q ↦ ∃ w B, (splitLeadingU (stepSetU rU sU) Q).2 = w :: B ∧ w ∈ stepSetW rW)] :
    (∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
        (fun Q ↦ (splitLeadingU (stepSetU rU sU) Q).2 = []),
      ((ascentLengths (stepSetU rU sU) Q).map f).prod) +
    (∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
        (fun Q ↦ ∃ w B, (splitLeadingU (stepSetU rU sU) Q).2 = w :: B ∧ w ∈ stepSetW rW),
      ((ascentLengths (stepSetU rU sU) Q).map f).prod) =
      PowerSeries.coeff n ((weightSeries f).subst
        (evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rU sU))) := by
  classical
  let P := pathSeries rU sU rV sV rW f; let W : R⟦X⟧ := univarStepSeries rW; let y₀ := W * P
  have hy0 : PowerSeries.constantCoeff y₀ = 0 := by
    simp [y₀, W, map_mul, constantCoeff_univarStepSeries]
  let U₀ := evalOuter y₀ (bivariateStepSeries rU sU)
  let U_t : R⟦X⟧ := ∑ dk ∈ stepBox (stepSetU rU sU) n, (PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2
  have hU_const : PowerSeries.constantCoeff U₀ = 0 :=
    constantCoeff_evalOuter y₀ (constantCoeff_coeff_bivariateStepSeries rU sU)
  have hU_trunc : ∀ m ≤ n, PowerSeries.coeff m U₀ = PowerSeries.coeff m U_t := fun m hm ↦
    coeff_evalOuter_bivariate_trunc hinjU hy0 (mem_stepBox (stepSetU rU sU) n) hm
  rw [coeff_subst_eq_trunc (weightSeries f) hU_const hU_trunc n le_rfl,
    sum_uPathsUpTo_eq rU sU f y₀ n, map_sum]
  simp_rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter_add_sum_filter_not (s := uPathsUpTo rU sU n)
    (p := fun L ↦ (pathEnd (0, 0) L).2.toNat = 0)]
  congr 1
  · exact coeff_case_one_nil_eq rU sU rV sV rW f y₀ n
  · let L_set := (uPathsUpTo rU sU n).filter
      fun L ↦ (pathEnd (0, 0) L).1.toNat ≤ n ∧ (pathEnd (0, 0) L).2.toNat ≠ 0
    let midW (L : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
      ((Finset.antidiagonal (n - (pathEnd (0, 0) L).1.toNat)).filter
        (fun cd ↦ ((cd.1 : ℤ), -1) ∈ stepSetW rW)).image (fun cd ↦ ((cd.1 : ℤ), -1))
    have hW_step :
        (∑ L ∈ (uPathsUpTo rU sU n).filter (fun L ↦ (pathEnd (0, 0) L).2.toNat ≠ 0),
          stepWeight f L.length *
            (if (pathEnd (0, 0) L).1.toNat ≤ n then
              PowerSeries.coeff (n - (pathEnd (0, 0) L).1.toNat)
                (y₀ ^ (pathEnd (0, 0) L).2.toNat)
            else 0)) =
        ∑ L ∈ L_set, ∑ s ∈ midW L,
          ∑ B ∈ nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW
            ((pathEnd (0, 0) L).2 + s.2).toNat (n - ((pathEnd (0, 0) L).1 + s.1).toNat)),
            stepWeight f L.length * ((ascentLengths (stepSetU rU sU) B).map f).prod := by
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr (by ext L; simp only [L_set, Finset.mem_filter]; tauto) fun L hL ↦ ?_
      simp only [L_set, Finset.mem_filter] at hL
      have hupos : 1 ≤ (pathEnd (0, 0) L).2.toNat := Nat.pos_of_ne_zero hL.2.2
      have hy_pow : y₀ ^ (pathEnd (0, 0) L).2.toNat =
          W * (P * y₀ ^ ((pathEnd (0, 0) L).2.toNat - 1)) := by
        have hsub : (pathEnd (0, 0) L).2.toNat = ((pathEnd (0, 0) L).2.toNat - 1) + 1 :=
          (Nat.sub_add_cancel hupos).symm
        conv_lhs => rw [hsub, pow_succ']
        simp only [y₀]; ring
      rw [hy_pow, PowerSeries.coeff_mul]; dsimp only [W, midW]
      rw [sum_antidiag_univarStepSeries hinjW _ (fun d ↦ PowerSeries.coeff d
        (P * y₀ ^ ((pathEnd (0, 0) L).2.toNat - 1))), Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun cd hcd ↦ ?_
        have hcd' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hcd).1
        have hLU : ∀ s ∈ L, s ∈ stepSetU rU sU := fun s hs ↦
          ((mem_uPathsUpTo rU sU n L).mp hL.1).2 s hs |>.1
        obtain ⟨hx0, hy0', _⟩ := pathEnd_coord_nonneg_of_U hLU
        have h1 : ((pathEnd (0, 0) L).2 + -1).toNat = (pathEnd (0, 0) L).2.toNat - 1 := by omega
        have h2 : n - ((pathEnd (0, 0) L).1 + (cd.1 : ℤ)).toNat = cd.2 := by omega
        rw [← coeff_pow_weightedPathFrom rU sU rV sV rW hinjW f _ cd.2, weightedPathFrom_def,
          Finset.mul_sum, h1, h2]
      · intro cd₁ hcd₁ cd₂ hcd₂ heq
        have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hcd₁).1
        have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hcd₂).1
        have hf : cd₁.1 = cd₂.1 := Int.ofNat.inj (congrArg Prod.fst heq)
        exact Prod.ext hf (by have := h1.trans h2.symm; omega)
    rw [hW_step]
    refine sum_filter_splitLeadingU_cons_eq rU sU rV sV rW f n (stepSetW rW)
      (fun _ hs ↦ mem_allowedStepSet_iff.mpr (Or.inr (Or.inr hs)))
      (disjoint_stepSetU_stepSetW rU sU rW) L_set
      (fun _ hL ↦ (Finset.mem_filter.mp hL).1) midW ?_ ?_
    · intro L hL s hs; simp only [L_set, Finset.mem_filter] at hL
      simp only [midW, Finset.mem_image, Finset.mem_filter, Finset.mem_antidiagonal] at hs
      rcases hs with ⟨cd, ⟨hcd, hw⟩, rfl⟩
      have hLU : ∀ t ∈ L, t ∈ stepSetU rU sU := fun t ht ↦
        ((mem_uPathsUpTo rU sU n L).mp hL.1).2 t ht |>.1
      obtain ⟨hx0, hy0', _⟩ := pathEnd_coord_nonneg_of_U hLU
      exact ⟨hw, by omega, by omega, by omega⟩
    · intro Q hQ_fin L s B hsp hsW; have hQ := mem_allowedPathFinset_iff.mp hQ_fin
      have hQ_eq : Q = L ++ s :: B :=
        (splitLeadingU_append (stepSetU rU sU) Q).symm.trans (by rw [hsp])
      have hL_fst : L = (splitLeadingU (stepSetU rU sU) Q).1 := (congrArg Prod.fst hsp).symm
      have hLU : ∀ t ∈ L, t ∈ stepSetU rU sU := fun t ht ↦ by
        rw [hL_fst] at ht; exact splitLeadingU_fst_mem _ Q t ht
      obtain ⟨hx0, hy0', _⟩ := pathEnd_coord_nonneg_of_U hLU
      obtain ⟨wk, hwk⟩ := mem_stepSetW_iff.mp hsW
      have hs_snd : s.2 = -1 := by have := congrArg Prod.snd hwk; omega
      have hs_pos : 1 ≤ s.1 := (allowedStepSet_bounds rU sU rV sV rW
        (mem_allowedStepSet_iff.mpr (Or.inr (Or.inr hsW)))).1
      have hLs_nonneg := hQ.prefix_nonneg (Q := L ++ [s])
        ⟨B, by rw [hQ_eq]; simp [List.append_assoc]⟩
      rw [pathEnd_append, pathEnd_singleton, hs_snd] at hLs_nonneg
      obtain ⟨hxn, hyn, _⟩ := tail_isNonnegLatticePath_of_append_cons rU sU rV sV rW
        hQ hQ_eq (by simp : pathEnd (0, (0 : ℤ)) L = pathEnd (0, 0) L) (by omega) (by omega)
      have hL_mem : L ∈ uPathsUpTo rU sU n :=
        mem_uPathsUpTo_of_end_le hLU (by omega) (by omega)
      have hL_set : L ∈ L_set := Finset.mem_filter.mpr ⟨hL_mem, by omega, by omega⟩
      have hs_eq : ((s.1.toNat : ℤ), -1) = s :=
        Prod.ext (Int.toNat_of_nonneg (by omega)) hs_snd.symm
      refine ⟨hL_set, Finset.mem_image.mpr
        ⟨(s.1.toNat, n - ((pathEnd (0, 0) L).1.toNat + s.1.toNat)),
          Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), ?_⟩, hs_eq⟩⟩
      rwa [hs_eq]

private lemma coeff_case_two_eq {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjU : Function.Injective fun i ↦ (rU i, sU i))
    (hinjV : Function.Injective fun j ↦ (rV j, sV j))
    (hinjW : Function.Injective rW)
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (f : ℕ+ → R) (n : ℕ)
    [DecidablePred
      (fun Q ↦ ∃ v B, (splitLeadingU (stepSetU rU sU) Q).2 = v :: B ∧ v ∈ stepSetV rV sV)] :
    (∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
        (fun Q ↦ ∃ v B, (splitLeadingU (stepSetU rU sU) Q).2 = v :: B ∧ v ∈ stepSetV rV sV),
      ((ascentLengths (stepSetU rU sU) Q).map f).prod) =
      PowerSeries.coeff n ((weightSeries f).subst
        (evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rU sU)) *
        (pathSeries rU sU rV sV rW f *
          evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
            (bivariateStepSeries rV sV))) := by
  classical
  let P := pathSeries rU sU rV sV rW f; let W : R⟦X⟧ := univarStepSeries rW; let y₀ := W * P
  let B_U := stepBox (stepSetU rU sU) n; let B_V := stepBox (stepSetV rV sV) n
  have hB_V' : ∀ dk : ℕ × ℕ, dk ∈ B_V ↔
      1 ≤ dk.1 ∧ dk.1 ≤ n ∧ dk.2 ≤ n ∧ ((dk.1 : ℤ), (dk.2 : ℤ)) ∈ stepSetU rV sV := by
    intro dk; rw [← stepSetV_eq_stepSetU]; exact mem_stepBox (stepSetV rV sV) n dk
  have hy0 : PowerSeries.constantCoeff y₀ = 0 := by
    simp [y₀, W, map_mul, constantCoeff_univarStepSeries]
  let U₀ := evalOuter y₀ (bivariateStepSeries rU sU)
  let V₀ := evalOuter y₀ (bivariateStepSeries rV sV)
  let U_t : R⟦X⟧ := ∑ dk ∈ B_U, (PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2
  let V_t : R⟦X⟧ := ∑ dk ∈ B_V, (PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2
  let FU_t : R⟦X⟧ :=
    ∑ ℓ ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff ℓ (weightSeries f)) * U_t ^ ℓ
  have hU_const : PowerSeries.constantCoeff U₀ = 0 :=
    constantCoeff_evalOuter y₀ (constantCoeff_coeff_bivariateStepSeries rU sU)
  have hU_trunc : ∀ m ≤ n, PowerSeries.coeff m U₀ = PowerSeries.coeff m U_t := fun m hm ↦
    coeff_evalOuter_bivariate_trunc hinjU hy0 (mem_stepBox (stepSetU rU sU) n) hm
  have hFU_trunc :
      ∀ m ≤ n, PowerSeries.coeff m ((weightSeries f).subst U₀) = PowerSeries.coeff m FU_t :=
    coeff_subst_eq_trunc (weightSeries f) hU_const hU_trunc
  have hV_trunc : ∀ m ≤ n, PowerSeries.coeff m V₀ = PowerSeries.coeff m V_t := fun m hm ↦
    coeff_evalOuter_bivariate_trunc hinjV hy0 hB_V' hm
  rw [coeff_mul_eq_of_forall_coeff_le hFU_trunc
    (coeff_mul_eq_of_forall_coeff_le (fun _ _ ↦ rfl) hV_trunc) n le_rfl]
  have hprod_expand :
      FU_t * (P * V_t) =
        ∑ L ∈ uPathsUpTo rU sU n, ∑ dk ∈ B_V,
          PowerSeries.C (stepWeight f L.length) *
            ((PowerSeries.X : R⟦X⟧) ^ ((pathEnd (0, 0) L).1.toNat + dk.1) *
              (P * y₀ ^ ((pathEnd (0, 0) L).2.toNat + dk.2))) := by
    rw [show FU_t = _ from sum_uPathsUpTo_eq rU sU f y₀ n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L _ ↦ ?_; simp only [V_t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dk _ ↦ ?_; rw [pow_add, pow_add]; ring
  rw [hprod_expand, map_sum]
  simp_rw [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  dsimp only [P, y₀, W]
  simp_rw [← coeff_pow_weightedPathFrom rU sU rV sV rW hinjW f, weightedPathFrom_def]
  let midV (L : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
    (B_V.filter fun dk ↦ (pathEnd (0, 0) L).1.toNat + dk.1 ≤ n).image
      fun dk ↦ ((dk.1 : ℤ), (dk.2 : ℤ))
  have hV_step :
      (∑ L ∈ uPathsUpTo rU sU n, ∑ dk ∈ B_V,
        stepWeight f L.length *
          (if (pathEnd (0, 0) L).1.toNat + dk.1 ≤ n then
            ∑ B ∈ nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW
              ((pathEnd (0, 0) L).2.toNat + dk.2) (n - ((pathEnd (0, 0) L).1.toNat + dk.1))),
              ((ascentLengths (stepSetU rU sU) B).map f).prod
          else 0)) =
      ∑ L ∈ uPathsUpTo rU sU n, ∑ s ∈ midV L,
        ∑ B ∈ nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW
          ((pathEnd (0, 0) L).2 + s.2).toNat (n - ((pathEnd (0, 0) L).1 + s.1).toNat)),
          stepWeight f L.length * ((ascentLengths (stepSetU rU sU) B).map f).prod := by
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]; dsimp only [midV]; rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun dk _ ↦ ?_
      have hLU : ∀ s ∈ L, s ∈ stepSetU rU sU := fun s hs ↦
        ((mem_uPathsUpTo rU sU n L).mp hL).2 s hs |>.1
      obtain ⟨hx0, hy0', _⟩ := pathEnd_coord_nonneg_of_U hLU
      have h1 : ((pathEnd (0, 0) L).2 + (dk.2 : ℤ)).toNat = (pathEnd (0, 0) L).2.toNat + dk.2 := by
        omega
      have h2 : ((pathEnd (0, 0) L).1 + (dk.1 : ℤ)).toNat = (pathEnd (0, 0) L).1.toNat + dk.1 := by
        omega
      rw [Finset.mul_sum, h1, h2]
    · intro dk₁ _ dk₂ _ heq
      exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst heq))
        (Int.ofNat.inj (congrArg Prod.snd heq))
  rw [hV_step]
  refine sum_filter_splitLeadingU_cons_eq rU sU rV sV rW f n (stepSetV rV sV)
    (fun _ hs ↦ mem_allowedStepSet_iff.mpr (Or.inr (Or.inl hs))) hdisjUV
    (uPathsUpTo rU sU n) Subset.rfl midV ?_ ?_
  · intro L hL s hs; simp only [midV, Finset.mem_image, Finset.mem_filter] at hs
    rcases hs with ⟨dk, ⟨hdk, hle⟩, rfl⟩
    have hLU : ∀ t ∈ L, t ∈ stepSetU rU sU := fun t ht ↦
      ((mem_uPathsUpTo rU sU n L).mp hL).2 t ht |>.1
    obtain ⟨hx0, hy0', _⟩ := pathEnd_coord_nonneg_of_U hLU
    exact ⟨((mem_stepBox _ n dk).mp hdk).2.2.2, by omega, by omega, by omega⟩
  · intro Q hQ_fin L s B hsp hsV; have hQ := mem_allowedPathFinset_iff.mp hQ_fin
    have hQ_eq : Q = L ++ s :: B :=
      (splitLeadingU_append (stepSetU rU sU) Q).symm.trans (by rw [hsp])
    have hL_fst : L = (splitLeadingU (stepSetU rU sU) Q).1 := (congrArg Prod.fst hsp).symm
    have hLU : ∀ t ∈ L, t ∈ stepSetU rU sU := fun t ht ↦ by
      rw [hL_fst] at ht; exact splitLeadingU_fst_mem _ Q t ht
    obtain ⟨hx0, hy0', _⟩ := pathEnd_coord_nonneg_of_U hLU
    obtain ⟨vj, hvj⟩ := mem_stepSetV_iff.mp hsV
    have hs_bounds : 1 ≤ s.1 ∧ 0 ≤ s.2 := by
      have h1 : 1 ≤ (rV vj : ℕ) := (rV vj).pos
      have h1' : s.1 = ((rV vj : ℕ) : ℤ) := (congrArg Prod.fst hvj).symm
      have h2' : s.2 = ((sV vj : ℕ) : ℤ) := (congrArg Prod.snd hvj).symm
      omega
    obtain ⟨hxn, hyn, _⟩ := tail_isNonnegLatticePath_of_append_cons rU sU rV sV rW
      hQ hQ_eq (by simp : pathEnd (0, (0 : ℤ)) L = pathEnd (0, 0) L) (by omega) (by omega)
    have hL_mem : L ∈ uPathsUpTo rU sU n := mem_uPathsUpTo_of_end_le hLU (by omega) (by omega)
    have hs_eq : ((s.1.toNat : ℤ), (s.2.toNat : ℤ)) = s :=
      Prod.ext (Int.toNat_of_nonneg (by omega)) (Int.toNat_of_nonneg hs_bounds.2)
    refine ⟨hL_mem, Finset.mem_image.mpr ⟨(s.1.toNat, s.2.toNat),
      Finset.mem_filter.mpr ⟨(mem_stepBox (stepSetV rV sV) n (s.1.toNat, s.2.toNat)).mpr
        ⟨by omega, by omega, by omega, by rwa [hs_eq]⟩, by omega⟩, hs_eq⟩⟩

/-- The master functional equation over an arbitrary commutative ring `R`, relating the
ascent-weighted path generating function `P(x)` to `F(U(x, W(x)P(x))) (1 + P(x) V(x, W(x)P(x)))`
under step-parametrization injectivity on `I`, `J`, `K` and disjointness of `stepSetU` and
`stepSetV`. -/
theorem master_functional_equation_ring {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjU : Function.Injective fun i ↦ (rU i, sU i))
    (hinjV : Function.Injective fun j ↦ (rV j, sV j))
    (hinjW : Function.Injective rW)
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (f : ℕ+ → R) :
    pathSeries rU sU rV sV rW f =
      (weightSeries f).subst
        (evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rU sU)) *
      (1 + pathSeries rU sU rV sV rW f *
        evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rV sV)) := by
  classical
  ext n; rw [coeff_pathSeries, weightedPathSum_def]
  have hpart :
      (∑ Q ∈ allowedPathFinset rU sU rV sV rW n, ((ascentLengths (stepSetU rU sU) Q).map f).prod) =
        ((∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
            (fun Q ↦ (splitLeadingU (stepSetU rU sU) Q).2 = []),
          ((ascentLengths (stepSetU rU sU) Q).map f).prod) +
        (∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
            (fun Q ↦ ∃ w B, (splitLeadingU (stepSetU rU sU) Q).2 = w :: B ∧ w ∈ stepSetW rW),
          ((ascentLengths (stepSetU rU sU) Q).map f).prod)) +
        (∑ Q ∈ (allowedPathFinset rU sU rV sV rW n).filter
            (fun Q ↦ ∃ v B, (splitLeadingU (stepSetU rU sU) Q).2 = v :: B ∧ v ∈ stepSetV rV sV),
          ((ascentLengths (stepSetU rU sU) Q).map f).prod) := by
    let P_nil := (allowedPathFinset rU sU rV sV rW n).filter
      fun Q ↦ (splitLeadingU (stepSetU rU sU) Q).2 = []
    let P_W := (allowedPathFinset rU sU rV sV rW n).filter
      fun Q ↦ ∃ w B, (splitLeadingU (stepSetU rU sU) Q).2 = w :: B ∧ w ∈ stepSetW rW
    let P_V := (allowedPathFinset rU sU rV sV rW n).filter
      fun Q ↦ ∃ v B, (splitLeadingU (stepSetU rU sU) Q).2 = v :: B ∧ v ∈ stepSetV rV sV
    have hd1 : Disjoint P_nil P_W := Finset.disjoint_left.mpr fun Q h1 h2 ↦ by
      simp only [P_nil, P_W, Finset.mem_filter] at h1 h2; obtain ⟨w, B, hT, _⟩ := h2.2
      rw [h1.2] at hT; simp at hT
    have hd2 : Disjoint (P_nil ∪ P_W) P_V := Finset.disjoint_left.mpr fun Q h1 h2 ↦ by
      simp only [Finset.mem_union, P_nil, P_W, P_V, Finset.mem_filter] at h1 h2
      obtain ⟨v, B, hv_eq, hv⟩ := h2.2; rcases h1 with h1 | h1
      · rw [h1.2] at hv_eq; simp at hv_eq
      · obtain ⟨w, B', hw_eq, hw⟩ := h1.2; rw [hw_eq, List.cons.injEq] at hv_eq
        rw [hv_eq.1] at hw; exact Set.disjoint_left.mp (disjoint_stepSetV_stepSetW rV sV rW) hv hw
    have hunion : allowedPathFinset rU sU rV sV rW n = P_nil ∪ P_W ∪ P_V := by
      ext Q; simp only [Finset.mem_union, P_nil, P_W, P_V, Finset.mem_filter]
      constructor
      · intro hQ; have hQm := mem_allowedPathFinset_iff.mp hQ
        rcases splitLeadingU_snd_spec (stepSetU rU sU) Q with hnil | ⟨b, B, hb_eq, hb_not_U⟩
        · exact Or.inl (Or.inl ⟨hQ, hnil⟩)
        · have hb_mem : b ∈ Q := by
            have := splitLeadingU_append (stepSetU rU sU) Q; rw [hb_eq] at this; rw [← this]; simp
          rcases mem_allowedStepSet_iff.mp (hQm.step_mem hb_mem) with hbU | hbV | hbW
          · exact False.elim (hb_not_U hbU)
          · exact Or.inr ⟨hQ, b, B, hb_eq, hbV⟩
          · exact Or.inl (Or.inr ⟨hQ, b, B, hb_eq, hbW⟩)
      · rintro ((h | h) | h) <;> exact h.1
    conv_lhs => rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
  rw [hpart, coeff_case_one_eq rU sU rV sV rW hinjU hinjW f n,
    coeff_case_two_eq rU sU rV sV rW hinjU hinjV hinjW hdisjUV f n, ← map_add, mul_add, mul_one]

/-- The master functional equation over `ℂ`, relating the ascent-weighted path generating function
`P(x)` to `F(U(x, W(x)P(x))) (1 + P(x) V(x, W(x)P(x)))` under step-parametrization injectivity
on `I`, `J`, `K` and disjointness of `stepSetU` and `stepSetV`. -/
theorem master_functional_equation {I J K : Type*}
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjU : Function.Injective fun i ↦ (rU i, sU i))
    (hinjV : Function.Injective fun j ↦ (rV j, sV j))
    (hinjW : Function.Injective rW)
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (f : ℕ+ → ℂ) :
    pathSeries rU sU rV sV rW f =
      (weightSeries f).subst
        (evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rU sU)) *
      (1 + pathSeries rU sU rV sV rW f *
        evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rV sV)) :=
  master_functional_equation_ring rU sU rV sV rW hinjU hinjV hinjW hdisjUV f

end MasterTheorem

end Papers.arxiv_2501_01152
