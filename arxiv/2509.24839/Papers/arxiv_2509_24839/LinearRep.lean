module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Björn Kriepke, Gohar Kyureghyan,
   "There are siblings of χ which are permutations for n even", arXiv:2509.24839 (v1),
   https://arxiv.org/abs/2509.24839. Original paper copyright (c) 2025 Björn Kriepke and
   Gohar Kyureghyan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.Vectorial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2509_24839.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear Representation, Algebraic Degree, and Basis of `Γ_n`

Formalizes the linear-algebraic and degree theory of $\Gamma_n = \mathrm{span}\{\gamma_{2k} :
k \ge 0\}$ from Section 2 (and the odd-$n$ preliminaries used in Sections 3–4) of Kriepke and
Kyureghyan (`arXiv:2509.24839v1`):

- Even-$n$ eventual periodicity of $\gamma_{2k}$ (`gamma_two_mul_eq_mod_of_even`,
  `gamma_two_mul_eq_of_mod_eq`, `gamma_two_mul_eq_half_add_mod`, `gamma_two_mul_eq_sub` — Lemmas 1
  and 2).
- Odd-$n$ vanishing for $2k \ge n + 1$ (`gamma_eq_zero_of_odd`), $\mathbb{F}_2$-linear
  independence, and exact algebraic degree (`vecAlgebraicDegree_sum_gamma_of_odd`,
  `gamma_linearIndependent_of_odd`, `vecAlgebraicDegree_gamma_of_odd`).
- Even-$n$ $\mathbb{F}_2$-linear independence of $\{\gamma_0, \gamma_2, \dots, \gamma_{2n-2}\}$
  (`gamma_linearIndependent_of_even` — Lemma 3), exact algebraic degree of $\gamma_{2k}$
  (`vecAlgebraicDegree_gamma_of_even` — Lemma 4), and $n$-dimensional basis of $\Gamma_n$
  (`gammaSubspaceBasisOfEven`, `finrank_gammaSubspace_of_even` — Lemma 5).
- Example 1 (`example1_odd_seven_gamma_eight`, `example1_even_six`).
- Kernel characterization and $\mathbb{F}_2$-linear equivalences $\psi : \mathcal{R}_n \simeqₗ
  \Gamma_n$ and $\varphi : \Gamma_n \simeqₗ \mathcal{R}_n$ (`evalGammas_eq_iff_rQuotMk_eq`,
  `psiLinearMap`, `psiLinearEquiv`, `phiLinearEquiv`).

## Main declarations

- `Papers.«arxiv-2509.24839».gamma_two_mul_eq_mod_of_even`,
  `Papers.«arxiv-2509.24839».gamma_two_mul_eq_sub`: Lemmas 1 and 2.
- `Papers.«arxiv-2509.24839».gamma_linearIndependent_of_even`,
  `Papers.«arxiv-2509.24839».vecAlgebraicDegree_gamma_of_even`,
  `Papers.«arxiv-2509.24839».gammaSubspaceBasisOfEven`: Lemmas 3, 4, and 5.
- `Papers.«arxiv-2509.24839».psiLinearEquiv`, `Papers.«arxiv-2509.24839».phiLinearEquiv`:
  $\mathbb{F}_2$-linear equivalences between $\mathcal{R}_n$ and $\Gamma_n$ for even $n$.

## Source correspondence

- `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`): Section 2
  (Example 1, Lemmas 1–5, and $\mathbb{F}_2$-linear maps $\psi, \varphi$).
-/

@[expose] public section

namespace Papers.arxiv_2509_24839

open BooleanFunction Polynomial

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_mul_one_add_self (a : ZMod 2) : a * (1 + a) = 0 := by
  fin_cases a <;> rfl

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.coe_add, Pi.add_apply, ih]

/-! ### Lemmas 1 & 2: Periodicity of `γ_{2k}` for Even `n` -/

section PeriodicityEven

private lemma prod_mod_eq_of_le {M : Type*} [CommMonoid M] (g : ℕ → M)
    (hsq : ∀ r, g r * g r = g r) {m k : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    (∏ j ∈ Finset.range k, g (j % m)) = ∏ j ∈ Finset.range m, g j := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  | succ k _ ih =>
    rw [Finset.prod_range_succ, ih]
    have hmem : k % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt k hm)
    rw [← Finset.mul_prod_erase (Finset.range m) g hmem, mul_right_comm, hsq (k % m)]

/-- For `Even n` and
`n / 2 ≤ k`,
$\gamma_{2k}(x) = S^{2k \bmod n} x \odot \prod_{j=0}^{n/2 - 1} (\mathbf{1} + S^{2j+1} x)$. -/
theorem gamma_two_mul_eq_mod_of_even {n : ℕ} (hn : Even n) {k : ℕ} (hk : n / 2 ≤ k)
    (x : Fin n → ZMod 2) :
    gamma n (2 * k) x =
      (shiftLeft n)^[(2 * k) % n] x *
        ∏ j ∈ Finset.range (n / 2), (1 + (shiftLeft n)^[2 * j + 1] x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · ext i; exact i.elim0
  · obtain ⟨m, rfl⟩ := hn
    have hm : 0 < m := by omega
    have hm2 : (m + m) / 2 = m := by omega
    have hk' : m ≤ k := by omega
    rw [gamma_def, Nat.mul_div_right k (by decide : 0 < 2),
      shiftLeft_iterate_mod (m + m) (2 * k) x, hm2]
    congr 1
    have hcongr : (∏ j ∈ Finset.range k, (1 + (shiftLeft (m + m))^[2 * j + 1] x)) =
        ∏ j ∈ Finset.range k, (1 + (shiftLeft (m + m))^[2 * (j % m) + 1] x) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ext i
      simp only [Pi.add_apply, Pi.one_apply, shiftLeft_iterate_apply]
      congr 2
      ext
      have hdiv : i.val + (2 * j + 1) = (m + m) * (j / m) + (i.val + (2 * (j % m) + 1)) := by
        calc i.val + (2 * j + 1) = i.val + (2 * (m * (j / m) + j % m) + 1) := by
              rw [Nat.div_add_mod]
          _ = (m + m) * (j / m) + (i.val + (2 * (j % m) + 1)) := by ring
      change (i.val + (2 * j + 1)) % (m + m) = (i.val + (2 * (j % m) + 1)) % (m + m)
      rw [hdiv, Nat.mul_add_mod]
    rw [hcongr]
    refine prod_mod_eq_of_le (fun r ↦ 1 + (shiftLeft (m + m))^[2 * r + 1] x)
      (fun r ↦ ?_) hm hk'
    ext i
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply]
    generalize (shiftLeft (m + m))^[2 * r + 1] x i = b
    fin_cases b <;> rfl

/-- If `Even n`, `n / 2 ≤ k`, `n / 2 ≤ k'`, and `(2 * k) % n = (2 * k') % n`,
then `gamma n (2 * k) = gamma n (2 * k')`. -/
theorem gamma_two_mul_eq_of_mod_eq {n : ℕ} (hn : Even n) {k k' : ℕ}
    (hk : n / 2 ≤ k) (hk' : n / 2 ≤ k') (hmod : (2 * k) % n = (2 * k') % n) :
    gamma n (2 * k) = gamma n (2 * k') := by
  ext x
  rw [gamma_two_mul_eq_mod_of_even hn hk x, gamma_two_mul_eq_mod_of_even hn hk' x, hmod]

/-- If `Even n` and `n ≤ 2 * k`, then
$\gamma_{2k} = \gamma_{2(n/2 + k \bmod (n/2))}$. -/
theorem gamma_two_mul_eq_half_add_mod {n : ℕ} (hn : Even n) {k : ℕ} (hk : n ≤ 2 * k) :
    gamma n (2 * k) = gamma n (2 * (n / 2 + k % (n / 2))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · ext x i; exact i.elim0
  · obtain ⟨m, rfl⟩ := hn
    have hm : 0 < m := by omega
    have hm2 : (m + m) / 2 = m := by omega
    refine gamma_two_mul_eq_of_mod_eq ⟨m, rfl⟩ (by omega) (by omega) ?_
    rw [hm2]
    have hdiv : 2 * k = (m + m) * (k / m) + 2 * (k % m) := by
      calc 2 * k = 2 * (m * (k / m) + k % m) := by rw [Nat.div_add_mod]
        _ = (m + m) * (k / m) + 2 * (k % m) := by ring
    have hlt : 2 * (k % m) < m + m := by
      have := Nat.mod_lt k hm
      omega
    calc (2 * k) % (m + m) = ((m + m) * (k / m) + 2 * (k % m)) % (m + m) := by rw [hdiv]
      _ = (2 * (k % m)) % (m + m) := Nat.mul_add_mod _ _ _
      _ = ((m + m) + 2 * (k % m)) % (m + m) := (Nat.add_mod_left _ _).symm
      _ = (2 * (m + k % m)) % (m + m) := by
          rw [show m + m + 2 * (k % m) = 2 * (m + k % m) by ring]

/-- If `Even n` and `n ≤ k`, then
$\gamma_{2k} = \gamma_{2k - n}$ on $\mathbb{F}_2^n$. -/
theorem gamma_two_mul_eq_sub {n : ℕ} (hn : Even n) {k : ℕ} (hk : n ≤ k) :
    gamma n (2 * k) = gamma n (2 * k - n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · obtain ⟨m, rfl⟩ := hn
    have hk' : k - m ≤ k := Nat.sub_le k m
    have hsub : 2 * k - (m + m) = 2 * (k - m) := by omega
    rw [hsub]
    refine gamma_two_mul_eq_of_mod_eq ⟨m, rfl⟩ (by omega) (by omega) ?_
    have hsplit : 2 * k = (m + m) + 2 * (k - m) := by omega
    rw [hsplit, Nat.add_mod_left]

end PeriodicityEven

/-! ### Multilinear Indicator Polynomial Helpers & Shift-Invariant Algebraic Degree -/

section MultilinearHelpers

private noncomputable def monomOfSet {n : ℕ} (v₀ : Fin n) (t : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.single v₀ 1 + ∑ v ∈ t, Finsupp.single v 1

private lemma monomOfSet_apply_of_ne {n : ℕ} {v₀ v : Fin n} (hv : v ≠ v₀) (t : Finset (Fin n)) :
    monomOfSet v₀ t v = if v ∈ t then 1 else 0 := by
  classical
  simp only [monomOfSet, Finsupp.coe_add, Pi.add_apply]
  rw [Finsupp.single_eq_of_ne hv, zero_add, finsupp_finset_sum_apply]
  by_cases hvt : v ∈ t
  · rw [Finset.sum_eq_single v (fun u _ hu ↦ Finsupp.single_eq_of_ne hu.symm)
      (fun h ↦ absurd hvt h), Finsupp.single_eq_same, ite_eq_left hvt]
  · rw [Finset.sum_eq_zero (fun u hu ↦ Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hu hvt).symm),
      ite_eq_right hvt]

private lemma monomOfSet_injOn {n : ℕ} (v₀ : Fin n) (s : Finset (Fin n)) (hv₀ : v₀ ∉ s) :
    Set.InjOn (monomOfSet v₀) (s.powerset : Set (Finset (Fin n))) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at ht₁ ht₂
  ext v
  by_cases hvs : v ∈ s
  · have hvne : v ≠ v₀ := fun h ↦ hv₀ (h ▸ hvs)
    have h1 := congrArg (fun m : Fin n →₀ ℕ ↦ m v) heq
    rw [monomOfSet_apply_of_ne hvne t₁, monomOfSet_apply_of_ne hvne t₂] at h1
    by_cases h1mem : v ∈ t₁ <;> by_cases h2mem : v ∈ t₂ <;> simp_all
  · exact iff_of_false (fun h ↦ hvs (ht₁ h)) (fun h ↦ hvs (ht₂ h))

private lemma monomOfSet_degree {n : ℕ} {v₀ : Fin n} {s t : Finset (Fin n)}
    (hv₀ : v₀ ∉ s) (hts : t ⊆ s) :
    (monomOfSet v₀ t).sum (fun _ e ↦ e) = t.card + 1 := by
  classical
  have hv₀t : v₀ ∉ t := fun h ↦ hv₀ (hts h)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp only [monomOfSet, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  have h1 : (∑ x : Fin n, Finsupp.single v₀ 1 x) = 1 := by simp
  have h2 : (∑ x : Fin n, (∑ v ∈ t, Finsupp.single v 1) x) = t.card := by
    simp only [finsupp_finset_sum_apply]
    rw [Finset.sum_comm]
    simp
  rw [h1, h2, add_comm]

private noncomputable def indicatorProdPoly {n : ℕ} (v₀ : Fin n) (s : Finset (Fin n)) :
    MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.X v₀ * ∏ v ∈ s, (1 + MvPolynomial.X v)

private lemma indicatorProdPoly_eq_sum {n : ℕ} (v₀ : Fin n) (s : Finset (Fin n)) :
    indicatorProdPoly v₀ s =
      ∑ t ∈ s.powerset, MvPolynomial.monomial (monomOfSet v₀ t) (1 : ZMod 2) := by
  rw [indicatorProdPoly, Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hprod : (∏ x ∈ t, (MvPolynomial.X x : MvPolynomial (Fin n) (ZMod 2))) =
      MvPolynomial.monomial (∑ x ∈ t, Finsupp.single x 1) 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hts : t ∈ s.powerset := Finset.mem_powerset.mpr
        ((Finset.subset_insert a t).trans (Finset.mem_powerset.mp ‹_›))
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih hts, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, monomOfSet]

private lemma mem_support_indicatorProdPoly_iff {n : ℕ} {v₀ : Fin n} {s : Finset (Fin n)}
    (hv₀ : v₀ ∉ s) (m : Fin n →₀ ℕ) :
    m ∈ (indicatorProdPoly v₀ s).support ↔ ∃ t ∈ s.powerset, monomOfSet v₀ t = m := by
  classical
  rw [indicatorProdPoly_eq_sum, MvPolynomial.mem_support_iff]
  have hcoeff :
      (∑ t ∈ s.powerset, MvPolynomial.monomial (monomOfSet v₀ t) (1 : ZMod 2)).coeff m =
        ∑ t ∈ s.powerset, if monomOfSet v₀ t = m then (1 : ZMod 2) else 0 := by
    simp [MvPolynomial.coeff_monomial]
  rw [hcoeff]
  constructor
  · intro hne
    by_contra! hnone
    have hzero : (∑ t ∈ s.powerset, if monomOfSet v₀ t = m then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ ite_eq_right (hnone t ht)
    exact hne hzero
  · rintro ⟨t₀, ht₀, rfl⟩
    rw [Finset.sum_eq_single t₀
      (fun t ht hne ↦ ite_eq_right fun h ↦ hne (monomOfSet_injOn v₀ s hv₀ ht ht₀ h))
      (fun h ↦ absurd ht₀ h), ite_eq_left rfl]
    decide

private lemma isMultilinearPoly_indicatorProdPoly {n : ℕ} {v₀ : Fin n} {s : Finset (Fin n)}
    (hv₀ : v₀ ∉ s) :
    IsMultilinearPoly (indicatorProdPoly v₀ s) := by
  intro m hm i
  rcases (mem_support_indicatorProdPoly_iff hv₀ m).mp hm with ⟨t, ht, rfl⟩
  rw [Finset.mem_powerset] at ht
  by_cases hi : i = v₀
  · rw [hi]
    have hiv₀ : v₀ ∉ t := fun h ↦ hv₀ (ht h)
    simp only [monomOfSet, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      finsupp_finset_sum_apply]
    rw [Finset.sum_eq_zero (fun v hv ↦ Finsupp.single_eq_of_ne
      (Ne.symm (ne_of_mem_of_not_mem hv hiv₀)))]
    decide
  · rw [monomOfSet_apply_of_ne hi t]
    split_ifs <;> decide

private lemma totalDegree_indicatorProdPoly {n : ℕ} {v₀ : Fin n} {s : Finset (Fin n)}
    (hv₀ : v₀ ∉ s) :
    (indicatorProdPoly v₀ s).totalDegree = s.card + 1 := by
  rw [MvPolynomial.totalDegree]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm ↦ ?_
    rcases (mem_support_indicatorProdPoly_iff hv₀ m).mp hm with ⟨t, ht, rfl⟩
    rw [Finset.mem_powerset] at ht
    rw [monomOfSet_degree hv₀ ht]
    exact Nat.succ_le_succ (Finset.card_le_card ht)
  · have hmem : monomOfSet v₀ s ∈ (indicatorProdPoly v₀ s).support :=
      (mem_support_indicatorProdPoly_iff hv₀ _).mpr ⟨s, Finset.mem_powerset.mpr le_rfl, rfl⟩
    have hdeg := monomOfSet_degree hv₀ (le_rfl : s ⊆ s)
    exact hdeg ▸ Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem

private lemma eq_monomOfSet_of_mem_support_of_degree_eq {n : ℕ} {v₀ : Fin n} {s : Finset (Fin n)}
    (hv₀ : v₀ ∉ s) {m : Fin n →₀ ℕ} (hm : m ∈ (indicatorProdPoly v₀ s).support)
    (hdeg : m.sum (fun _ e ↦ e) = s.card + 1) :
    m = monomOfSet v₀ s := by
  rcases (mem_support_indicatorProdPoly_iff hv₀ m).mp hm with ⟨t, ht, rfl⟩
  rw [Finset.mem_powerset] at ht
  rw [monomOfSet_degree hv₀ ht] at hdeg
  have hts : t = s := Finset.eq_of_subset_of_card_le ht (by omega)
  subst hts
  rfl

private lemma isMultilinearPoly_rename_perm {σ : Type*} (e : Equiv.Perm σ)
    {p : MvPolynomial σ (ZMod 2)} (hp : IsMultilinearPoly p) :
    IsMultilinearPoly (MvPolynomial.rename e p) := by
  classical
  intro m hm i
  rw [MvPolynomial.support_rename_of_injective e.injective] at hm
  rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
  rw [Finsupp.mapDomain_equiv_apply]
  exact hp m₀ hm₀ (e.symm i)

private lemma totalDegree_rename_perm {σ : Type*} (e : Equiv.Perm σ)
    (p : MvPolynomial σ (ZMod 2)) :
    (MvPolynomial.rename e p).totalDegree = p.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_rename_le e p) ?_
  have h := MvPolynomial.totalDegree_rename_le e.symm (MvPolynomial.rename e p)
  rwa [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply] at h

/-- For any shift-invariant function `f : (Fin n → ZMod 2) → (Fin n → ZMod 2)` with `0 < n`,
its `vecAlgebraicDegree` equals the scalar `algebraicDegree` of its `0`-th coordinate. -/
theorem vecAlgebraicDegree_eq_coord_zero_of_shiftInvariant {n : ℕ} (hn0 : 0 < n)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hshift : ∀ x : Fin n → ZMod 2, f (shiftLeft n x) = shiftLeft n (f x)) :
    vecAlgebraicDegree f = algebraicDegree (fun x ↦ f x ⟨0, hn0⟩) := by
  have : NeZero n := ⟨hn0.ne'⟩
  have hiter : ∀ (r : ℕ) (x : Fin n → ZMod 2),
      f ((shiftLeft n)^[r] x) = (shiftLeft n)^[r] (f x) := by
    intro r x
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply' (shiftLeft n) r x, hshift, ih,
        ← Function.iterate_succ_apply' (shiftLeft n) r (f x)]
  have hcoord : ∀ (i : Fin n) (x : Fin n → ZMod 2),
      f x i = f ((shiftLeft n)^[i.val] x) ⟨0, hn0⟩ := by
    intro i x
    rw [hiter i.val x, shiftLeft_iterate_apply]
    congr 1
    ext
    simp [Nat.mod_eq_of_lt i.isLt]
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  refine vecAlgebraicDegree_eq_of_forall_eq fun i ↦ ?_
  let p₀ := anfPoly (fun x : Fin n → ZMod 2 ↦ f x ⟨0, hn0⟩)
  have hp₀ : IsMultilinearPoly p₀ := isMultilinearPoly_anfPoly _
  let e : Equiv.Perm (Fin n) := Equiv.addRight i
  have hp_rename : IsMultilinearPoly (MvPolynomial.rename e p₀) :=
    isMultilinearPoly_rename_perm e hp₀
  rw [algebraicDegree_eq_totalDegree_of_isMultilinearPoly hp_rename (fun x ↦ ?_),
    totalDegree_rename_perm e p₀,
    algebraicDegree_eq_totalDegree_of_isMultilinearPoly hp₀ (fun x ↦ eval_anfPoly _ x)]
  rw [MvPolynomial.eval_rename, eval_anfPoly, hcoord i x]
  congr 1
  ext j
  rw [shiftLeft_iterate_apply]
  congr 1

end MultilinearHelpers

/-! ### Lemmas 3, 4, 5: Linear Independence, Algebraic Degree, and Basis of `Γ_n` -/

section LinearIndependenceAndDegree

private def oddShiftEmb (n N : ℕ) (hN : 2 * N ≤ n) : Fin N ↪ Fin n where
  toFun j := ⟨2 * j.1 + 1, by omega⟩
  inj' a b h := by
    have hval := congrArg Fin.val h
    dsimp only at hval
    exact Fin.ext (by omega)

private def oddFinsetEven (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.map (oddShiftEmb n (min k (n / 2)) (by omega))

private lemma head_notMem_oddFinsetEven {n : ℕ} (hn : Even n) (hn0 : 0 < n) (r s : ℕ) :
    (⟨(2 * r) % n, Nat.mod_lt _ hn0⟩ : Fin n) ∉ oddFinsetEven n s := by
  obtain ⟨m, rfl⟩ := hn
  rw [oddFinsetEven, Finset.mem_map]
  rintro ⟨j, _, hj⟩
  have hval : 2 * j.1 + 1 = (2 * r) % (m + m) := congrArg Fin.val hj
  have hdiv : 2 * r = 2 * (m * (2 * r / (m + m))) + (2 * r) % (m + m) := by
    calc 2 * r = (m + m) * (2 * r / (m + m)) + (2 * r) % (m + m) :=
          (Nat.div_add_mod (2 * r) (m + m)).symm
      _ = 2 * (m * (2 * r / (m + m))) + (2 * r) % (m + m) := by ring
  rw [← hval] at hdiv
  omega

private lemma card_oddFinsetEven (n k : ℕ) :
    (oddFinsetEven n k).card = min k (n / 2) := by
  simp [oddFinsetEven]

private noncomputable def gammaCoordPolyEven (n : ℕ) (hn0 : 0 < n) (k : ℕ) :
    MvPolynomial (Fin n) (ZMod 2) :=
  indicatorProdPoly ⟨(2 * k) % n, Nat.mod_lt _ hn0⟩ (oddFinsetEven n k)

private lemma eval_gammaCoordPolyEven {n : ℕ} (hn : Even n) (hn0 : 0 < n) (k : ℕ)
    (x : Fin n → ZMod 2) :
    MvPolynomial.eval x (gammaCoordPolyEven n hn0 k) = gamma n (2 * k) x ⟨0, hn0⟩ := by
  rw [gammaCoordPolyEven, indicatorProdPoly, map_mul, MvPolynomial.eval_X, map_prod,
    oddFinsetEven, Finset.prod_map]
  simp only [map_add, map_one, MvPolynomial.eval_X]
  by_cases hk : k ≤ n / 2
  · rw [gamma_two_mul_apply]
    congr 1
    · congr 1; ext; simp
    · refine Finset.prod_bij (fun (j : Fin (min k (n / 2))) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_range.mpr (lt_of_lt_of_le j.2 (min_le_left k (n / 2))))
        (fun a _ b _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_min (Finset.mem_range.mp hj)
          (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)⟩, Finset.mem_univ _, rfl⟩)
        fun j _ ↦ ?_
      have hjlt : j.1 < k := lt_of_lt_of_le j.2 (min_le_left k (n / 2))
      congr 2; ext; simp only [zero_add]
      exact (Nat.mod_eq_of_lt (by omega : 2 * j.1 + 1 < n)).symm
  · have hkge : n / 2 ≤ k := Nat.le_of_not_ge hk
    rw [gamma_two_mul_eq_mod_of_even hn hkge x]
    simp only [Pi.mul_apply, Finset.prod_apply, Pi.add_apply, Pi.one_apply,
      shiftLeft_iterate_apply]
    congr 1
    · congr 1; ext; simp
    · refine Finset.prod_bij (fun (j : Fin (min k (n / 2))) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_range.mpr (lt_of_lt_of_le j.2 (min_le_right k (n / 2))))
        (fun a _ b _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_min (lt_of_lt_of_le (Finset.mem_range.mp hj) hkge)
          (Finset.mem_range.mp hj)⟩, Finset.mem_univ _, rfl⟩)
        fun j _ ↦ ?_
      have hjlt : j.1 < n / 2 := lt_of_lt_of_le j.2 (min_le_right k (n / 2))
      congr 2; ext; simp only [zero_add]
      exact (Nat.mod_eq_of_lt (by omega : 2 * j.1 + 1 < n)).symm

private lemma topMonom_even_inj {n : ℕ} (hn : Even n) (hn0 : 0 < n) {k₁ k₂ : Fin n}
    (heq : monomOfSet ⟨(2 * k₁.val) % n, Nat.mod_lt _ hn0⟩ (oddFinsetEven n k₁.val) =
           monomOfSet ⟨(2 * k₂.val) % n, Nat.mod_lt _ hn0⟩ (oddFinsetEven n k₂.val)) :
    k₁ = k₂ := by
  have h1 := monomOfSet_degree (head_notMem_oddFinsetEven hn hn0 k₁.val k₁.val)
    (le_rfl : oddFinsetEven n k₁.val ⊆ oddFinsetEven n k₁.val)
  have h2 := monomOfSet_degree (head_notMem_oddFinsetEven hn hn0 k₂.val k₂.val)
    (le_rfl : oddFinsetEven n k₂.val ⊆ oddFinsetEven n k₂.val)
  rw [heq, h2, card_oddFinsetEven, card_oddFinsetEven] at h1
  have hmin : min k₁.val (n / 2) = min k₂.val (n / 2) := by omega
  let v₁ : Fin n := ⟨(2 * k₁.val) % n, Nat.mod_lt _ hn0⟩
  have hv₁_val : (monomOfSet v₁ (oddFinsetEven n k₁.val)) v₁ = 1 := by
    simp only [monomOfSet, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      finsupp_finset_sum_apply]
    rw [Finset.sum_eq_zero (fun v hv ↦ Finsupp.single_eq_of_ne
      (Ne.symm (ne_of_mem_of_not_mem hv (head_notMem_oddFinsetEven hn hn0 k₁.val k₁.val)))),
      add_zero]
  rw [heq] at hv₁_val
  have hv₁_eq : v₁ = ⟨(2 * k₂.val) % n, Nat.mod_lt _ hn0⟩ := by
    by_contra hne
    rw [monomOfSet_apply_of_ne hne] at hv₁_val
    dsimp only [v₁] at hv₁_val
    split_ifs at hv₁_val with hmem
    exact head_notMem_oddFinsetEven hn hn0 k₁.val k₂.val hmem
  have hmod : (2 * k₁.val) % n = (2 * k₂.val) % n := congrArg Fin.val hv₁_eq
  obtain ⟨m, rfl⟩ := hn
  have hm2 : (m + m) / 2 = m := by omega
  rw [hm2] at hmin
  ext
  by_cases hk1 : k₁.val < m
  · have hmin1 : min k₁.val m = k₁.val := Nat.min_eq_left (by omega)
    omega
  · have hmin1 : min k₁.val m = m := Nat.min_eq_right (by omega)
    have hk2 : m ≤ k₂.val := by omega
    have hsplit1 : 2 * k₁.val = (m + m) + (2 * k₁.val - (m + m)) := by omega
    have hsplit2 : 2 * k₂.val = (m + m) + (2 * k₂.val - (m + m)) := by omega
    rw [hsplit1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
      hsplit2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
    omega

/-- Key polynomial degree and non-cancellation theorem for linear combinations of
$\gamma_0, \gamma_2, \dots, \gamma_{2n-2}$ when `n` is even and positive. -/
theorem vecAlgebraicDegree_sum_gamma_of_even {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    (c : Fin n → ZMod 2) (hc : c ≠ 0) :
    vecAlgebraicDegree (∑ k : Fin n, c k • gamma n (2 * k.val)) =
      (Finset.univ.filter fun k : Fin n ↦ c k ≠ 0).sup fun k ↦ min k.val (n / 2) + 1 := by
  let S := Finset.univ.filter fun k : Fin n ↦ c k ≠ 0
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hc
    ext k
    by_contra hck
    have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
    rw [hne] at this
    exact Finset.notMem_empty k this
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ k ∈ S, gammaCoordPolyEven n hn0 k.val
  have hP_ml : IsMultilinearPoly P := by
    intro m hm i
    have hm_union : m ∈ S.biUnion fun k : Fin n ↦ (gammaCoordPolyEven n hn0 k.val).support :=
      MvPolynomial.support_sum hm
    rcases Finset.mem_biUnion.mp hm_union with ⟨k, _, hmk⟩
    exact isMultilinearPoly_indicatorProdPoly
      (head_notMem_oddFinsetEven hn hn0 k.val k.val) m hmk i
  have hP_eval : ∀ x : Fin n → ZMod 2,
      MvPolynomial.eval x P = (∑ k : Fin n, c k • gamma n (2 * k.val)) x ⟨0, hn0⟩ := by
    intro x
    simp only [P, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsub : (∑ k ∈ S, c k * gamma n (2 * k.val) x ⟨0, hn0⟩) =
        ∑ k : Fin n, c k * gamma n (2 * k.val) x ⟨0, hn0⟩ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      have hck0 : c k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hck0, zero_mul]
    rw [← hsub]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne := (Finset.mem_filter.mp hk).2
    have hck1 : c k = 1 := by
      generalize h : c k = b
      fin_cases b
      · exact absurd h hne
      · rfl
    rw [hck1, one_mul, eval_gammaCoordPolyEven hn hn0 k.val x]
  have hshift : ∀ x : Fin n → ZMod 2,
      (∑ k : Fin n, c k • gamma n (2 * k.val)) (shiftLeft n x) =
        shiftLeft n ((∑ k : Fin n, c k • gamma n (2 * k.val)) x) := by
    intro x
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shiftLeft_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← shiftLeft_gamma, shiftLeft_apply]
  rw [vecAlgebraicDegree_eq_coord_zero_of_shiftInvariant hn0 _ hshift,
    algebraicDegree_eq_totalDegree_of_isMultilinearPoly hP_ml hP_eval]
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨k, hkS, hmk⟩
    have hle : m.sum (fun _ e ↦ e) ≤ (gammaCoordPolyEven n hn0 k.val).totalDegree :=
      Finset.le_sup (f := fun m' : Fin n →₀ ℕ ↦ m'.sum fun _ e ↦ e) hmk
    rw [gammaCoordPolyEven,
      totalDegree_indicatorProdPoly (head_notMem_oddFinsetEven hn hn0 k.val k.val),
      card_oddFinsetEven] at hle
    exact hle.trans (Finset.le_sup (f := fun k' : Fin n ↦ min k'.val (n / 2) + 1) hkS)
  · obtain ⟨k₀, hk₀S, hk₀eq⟩ := Finset.exists_mem_eq_sup S hS
      (fun k : Fin n ↦ min k.val (n / 2) + 1)
    rw [hk₀eq]
    let m₀ := monomOfSet ⟨(2 * k₀.val) % n, Nat.mod_lt _ hn0⟩ (oddFinsetEven n k₀.val)
    have hm₀_deg : m₀.sum (fun _ e ↦ e) = min k₀.val (n / 2) + 1 := by
      rw [monomOfSet_degree (head_notMem_oddFinsetEven hn hn0 k₀.val k₀.val) le_rfl,
        card_oddFinsetEven]
    have hm₀_supp : m₀ ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.sum_eq_single k₀]
      · rw [← MvPolynomial.mem_support_iff, gammaCoordPolyEven,
          mem_support_indicatorProdPoly_iff (head_notMem_oddFinsetEven hn hn0 k₀.val k₀.val)]
        exact ⟨oddFinsetEven n k₀.val, Finset.mem_powerset.mpr le_rfl, rfl⟩
      · intro k hkS hkne
        rw [← MvPolynomial.notMem_support_iff]
        intro hmem
        have hdeg_le : m₀.sum (fun _ e ↦ e) ≤ (gammaCoordPolyEven n hn0 k.val).totalDegree :=
          Finset.le_sup (f := fun m' : Fin n →₀ ℕ ↦ m'.sum fun _ e ↦ e) hmem
        rw [gammaCoordPolyEven,
          totalDegree_indicatorProdPoly (head_notMem_oddFinsetEven hn hn0 k.val k.val),
          card_oddFinsetEven, hm₀_deg] at hdeg_le
        have hdeg_ge : min k.val (n / 2) + 1 ≤ min k₀.val (n / 2) + 1 := by
          rw [← hk₀eq]
          exact Finset.le_sup (f := fun k' : Fin n ↦ min k'.val (n / 2) + 1) hkS
        have hdeg_eq : m₀.sum (fun _ e ↦ e) = (oddFinsetEven n k.val).card + 1 := by
          rw [hm₀_deg, card_oddFinsetEven]
          omega
        have hm_eq := eq_monomOfSet_of_mem_support_of_degree_eq
          (head_notMem_oddFinsetEven hn hn0 k.val k.val) hmem hdeg_eq
        exact hkne (topMonom_even_inj hn hn0 hm_eq).symm
      · intro hnot
        exact absurd hk₀S hnot
    exact hm₀_deg ▸
      Finset.le_sup (f := fun m' : Fin n →₀ ℕ ↦ m'.sum fun _ e ↦ e) hm₀_supp

/-- For `Even n`, the $n$ functions
$\gamma_0, \gamma_2, \dots, \gamma_{2n-2}$ are linearly independent over $\mathbb{F}_2$. -/
theorem gamma_linearIndependent_of_even {n : ℕ} (hn : Even n) :
    LinearIndependent (ZMod 2) (fun k : Fin n ↦ gamma n (2 * k.val)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact linearIndependent_empty_type
  · rw [Fintype.linearIndependent_iff]
    intro c hsum k
    by_contra hck
    have hc0 : c ≠ 0 := fun h ↦ hck (by simp [h])
    have hdeg := vecAlgebraicDegree_sum_gamma_of_even hn hn0 c hc0
    have hsum' : (∑ i : Fin n, c i • gamma n (2 * i.val)) = 0 := by
      simpa [Finset.univ] using hsum
    rw [hsum', vecAlgebraicDegree_zero] at hdeg
    have hkmem : k ∈ Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
    have hle : min k.val (n / 2) + 1 ≤ 0 := hdeg ▸
      Finset.le_sup (f := fun i : Fin n ↦ min i.val (n / 2) + 1) hkmem
    omega

/-- For `Even n` with `0 < n`, the algebraic
degree of $\gamma_{2k} : \mathbb{F}_2^n \to \mathbb{F}_2^n$ is $k + 1$ for $k \le n/2$ and
$n/2 + 1$ for $n/2 \le k$. -/
theorem vecAlgebraicDegree_gamma_of_even {n : ℕ} (hn : Even n) (hn0 : 0 < n) (k : ℕ) :
    vecAlgebraicDegree (gamma n (2 * k)) =
      if k ≤ n / 2 then k + 1 else n / 2 + 1 := by
  by_cases hkn : k < n
  · let k₀ : Fin n := ⟨k, hkn⟩
    let c : Fin n → ZMod 2 := fun i ↦ if i = k₀ then 1 else 0
    have hc : c ≠ 0 := fun h ↦ by
      have : c k₀ = 0 := congrFun h k₀
      simp [c] at this
    have hsum : (∑ i : Fin n, c i • gamma n (2 * i.val)) = gamma n (2 * k) := by
      rw [Finset.sum_eq_single k₀
        (fun i _ hi ↦ by simp [c, hi])
        (fun h ↦ absurd (Finset.mem_univ k₀) h)]
      simp [c, k₀]
    have hdeg := vecAlgebraicDegree_sum_gamma_of_even hn hn0 c hc
    rw [hsum] at hdeg
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) = {k₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c]
      split_ifs with hik <;> simp [hik]
    rw [hfilt, Finset.sup_singleton] at hdeg
    rw [hdeg]
    split_ifs with hle
    · simp [k₀, Nat.min_eq_left hle]
    · simp [k₀, Nat.min_eq_right (Nat.le_of_not_ge hle)]
  · have hkge : n ≤ k := Nat.le_of_not_lt hkn
    have hhalf : ¬ k ≤ n / 2 := by omega
    rw [ite_eq_right hhalf]
    obtain ⟨m, rfl⟩ := hn
    have hm : 0 < m := by omega
    let r := m + k % m
    have hrlt : r < m + m := by
      have := Nat.mod_lt k hm
      omega
    have heq : gamma (m + m) (2 * k) = gamma (m + m) (2 * r) := by
      simpa [r, show (m + m) / 2 = m by omega] using
        gamma_two_mul_eq_half_add_mod ⟨m, rfl⟩ (by omega : m + m ≤ 2 * k)
    rw [heq]
    let k₀ : Fin (m + m) := ⟨r, hrlt⟩
    let c : Fin (m + m) → ZMod 2 := fun i ↦ if i = k₀ then 1 else 0
    have hc : c ≠ 0 := fun h ↦ by
      have : c k₀ = 0 := congrFun h k₀
      simp [c] at this
    have hsum : (∑ i : Fin (m + m), c i • gamma (m + m) (2 * i.val)) =
        gamma (m + m) (2 * r) := by
      rw [Finset.sum_eq_single k₀
        (fun i _ hi ↦ by simp [c, hi])
        (fun h ↦ absurd (Finset.mem_univ k₀) h)]
      simp [c, k₀]
    have hdeg := vecAlgebraicDegree_sum_gamma_of_even ⟨m, rfl⟩ hn0 c hc
    rw [hsum] at hdeg
    have hfilt : (Finset.univ.filter fun i : Fin (m + m) ↦ c i ≠ 0) = {k₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c]
      split_ifs with hik <;> simp [hik]
    rw [hfilt, Finset.sup_singleton] at hdeg
    rw [hdeg]
    have hmin : min k₀.val ((m + m) / 2) = (m + m) / 2 := by
      apply Nat.min_eq_right
      dsimp [k₀, r]
      omega
    rw [hmin]

/-- On $\mathbb{F}_2^7$, $\gamma_8 = 0$. -/
theorem example1_odd_seven_gamma_eight : gamma 7 8 = 0 := by
  ext x i
  change gamma 7 8 x i = 0
  rw [show (8 : ℕ) = 2 * 4 from rfl, gamma_two_mul_apply]
  have hmem : 0 ∈ Finset.range 4 := Finset.mem_range.mpr (by decide)
  rw [← Finset.mul_prod_erase (Finset.range 4)
    (fun j ↦ 1 + x ⟨(i.val + (2 * j + 1)) % 7, Nat.mod_lt _ i.pos⟩) hmem, ← mul_assoc]
  have hmod : (i.val + 2 * 4) % 7 = (i.val + (2 * 0 + 1)) % 7 := by omega
  have hidx : (⟨(i.val + 2 * 4) % 7, Nat.mod_lt _ i.pos⟩ : Fin 7) =
      ⟨(i.val + (2 * 0 + 1)) % 7, Nat.mod_lt _ i.pos⟩ := Fin.ext hmod
  rw [hidx, zmod2_mul_one_add_self, zero_mul]

/-- On $\mathbb{F}_2^6$, $\gamma_{12} = \gamma_6$ and
$\gamma_{14} = \gamma_8$. -/
theorem example1_even_six : gamma 6 12 = gamma 6 6 ∧ gamma 6 14 = gamma 6 8 := by
  constructor
  · exact gamma_two_mul_eq_sub ⟨3, rfl⟩ (by decide : 6 ≤ 6)
  · exact gamma_two_mul_eq_sub ⟨3, rfl⟩ (by decide : 6 ≤ 7)

lemma gammaSubspace_eq_span_fin_of_even {n : ℕ} (hn : Even n) :
    GammaSubspace n = Submodule.span (ZMod 2) (Set.range fun k : Fin n ↦ gamma n (2 * k.val)) := by
  rw [gammaSubspace_def]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hkn : k < n
      · exact Submodule.subset_span ⟨⟨k, hkn⟩, rfl⟩
      · have hkge : n ≤ k := Nat.le_of_not_lt hkn
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · have h0 : gamma 0 (2 * k) = 0 := by ext x i; exact i.elim0
          change gamma 0 (2 * k) ∈ Submodule.span _ _
          rw [h0]
          exact Submodule.zero_mem _
        · have hsub : gamma n (2 * k) = gamma n (2 * (k - n / 2)) := by
            have heq := gamma_two_mul_eq_sub hn hkge
            rwa [show 2 * k - n = 2 * (k - n / 2) by obtain ⟨m, rfl⟩ := hn; omega] at heq
          change gamma n (2 * k) ∈ Submodule.span _ _
          rw [hsub]
          exact ih (k - n / 2) (by obtain ⟨m, rfl⟩ := hn; omega)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k.val, rfl⟩

/-- For `Even n`, $\{\gamma_0, \gamma_2, \dots, \gamma_{2n-2}\}$ is an
$\mathbb{F}_2$-basis of `GammaSubspace n`. -/
noncomputable def gammaSubspaceBasisOfEven {n : ℕ} (hn : Even n) :
    Module.Basis (Fin n) (ZMod 2) (GammaSubspace n) :=
  let v : Fin n → GammaSubspace n := fun k ↦
    ⟨gamma n (2 * k.val), gamma_two_mul_mem_gammaSubspace n k.val⟩
  have hv_li : LinearIndependent (ZMod 2) v :=
    (gamma_linearIndependent_of_even hn).of_comp (GammaSubspace n).subtype
  have hv_span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rw [← Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype (GammaSubspace n)),
      Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    exact (gammaSubspace_eq_span_fin_of_even hn).le
  Module.Basis.mk hv_li hv_span

/-- For `Even n`, `GammaSubspace n` has dimension `n` over
$\mathbb{F}_2$. -/
theorem finrank_gammaSubspace_of_even {n : ℕ} (hn : Even n) :
    Module.finrank (ZMod 2) (GammaSubspace n) = n := by
  rw [Module.finrank_eq_card_basis (gammaSubspaceBasisOfEven hn), Fintype.card_fin]

end LinearIndependenceAndDegree

/-! ### Odd-`n` Vanishing, Linear Independence, and Algebraic Degree -/

section OddTheory

/-- For odd $n \ge 1$ and $k \ge (n + 1) / 2$, $\gamma_{2k} = 0$ on $\mathbb{F}_2^n$. -/
theorem gamma_eq_zero_of_odd {n : ℕ} (hn : Odd n) {k : ℕ} (hk : (n + 1) / 2 ≤ k) :
    gamma n (2 * k) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hm_half : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hm_half] at hk
  ext x i
  change gamma (2 * m + 1) (2 * k) x i = 0
  rw [gamma_two_mul_apply]
  have hex : ∃ j₀ ∈ Finset.range k,
      (i.val + (2 * j₀ + 1)) % (2 * m + 1) = (i.val + 2 * k) % (2 * m + 1) := by
    by_cases hk2m : k ≤ 2 * m
    · refine ⟨k - m - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hsum : i.val + (2 * (k - m - 1) + 1) + (2 * m + 1) = i.val + 2 * k := by omega
      rw [← hsum, Nat.add_mod_right]
    · have hkge : 2 * m + 1 ≤ k := by omega
      set r := (2 * k) % (2 * m + 1)
      have hr_lt : r < 2 * m + 1 := Nat.mod_lt _ (by omega)
      by_cases hpar : r % 2 = 1
      · refine ⟨(r - 1) / 2, Finset.mem_range.mpr (by omega), ?_⟩
        rw [show 2 * ((r - 1) / 2) + 1 = r by omega, Nat.add_mod_mod]
      · have hpar0 : r % 2 = 0 := by omega
        refine ⟨(r + 2 * m) / 2, Finset.mem_range.mpr (by omega), ?_⟩
        have hsum : i.val + (2 * ((r + 2 * m) / 2) + 1) =
            (i.val + r) + (2 * m + 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.add_mod_mod]
  rcases hex with ⟨j₀, hj₀, hmod⟩
  rw [← Finset.mul_prod_erase (Finset.range k)
    (fun j ↦ 1 + x ⟨(i.val + (2 * j + 1)) % (2 * m + 1), Nat.mod_lt _ i.pos⟩) hj₀,
    ← mul_assoc]
  have hidx : (⟨(i.val + 2 * k) % (2 * m + 1), Nat.mod_lt _ i.pos⟩ : Fin (2 * m + 1)) =
      ⟨(i.val + (2 * j₀ + 1)) % (2 * m + 1), Nat.mod_lt _ i.pos⟩ := Fin.ext hmod.symm
  rw [hidx, zmod2_mul_one_add_self, zero_mul]

private def oddFinsetOdd (m k : ℕ) (hk : k ≤ m) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.map (oddShiftEmb (2 * m + 1) k (by omega))

private lemma head_notMem_oddFinsetOdd (m k : ℕ) (hk : k ≤ m) :
    (⟨2 * k, by omega⟩ : Fin (2 * m + 1)) ∉ oddFinsetOdd m k hk := by
  rw [oddFinsetOdd, Finset.mem_map]
  rintro ⟨j, _, h⟩
  have hval : 2 * j.1 + 1 = 2 * k := congrArg Fin.val h
  omega

private lemma card_oddFinsetOdd (m k : ℕ) (hk : k ≤ m) :
    (oddFinsetOdd m k hk).card = k := by
  simp [oddFinsetOdd]

private noncomputable def gammaCoordPolyOdd (m k : ℕ) (hk : k ≤ m) :
    MvPolynomial (Fin (2 * m + 1)) (ZMod 2) :=
  indicatorProdPoly ⟨2 * k, by omega⟩ (oddFinsetOdd m k hk)

private lemma eval_gammaCoordPolyOdd (m k : ℕ) (hk : k ≤ m)
    (x : Fin (2 * m + 1) → ZMod 2) :
    MvPolynomial.eval x (gammaCoordPolyOdd m k hk) =
      gamma (2 * m + 1) (2 * k) x ⟨0, by omega⟩ := by
  rw [gammaCoordPolyOdd, indicatorProdPoly, map_mul, MvPolynomial.eval_X, map_prod,
    oddFinsetOdd, Finset.prod_map]
  simp only [map_add, map_one, MvPolynomial.eval_X]
  have hprod_eq :
      (∏ j : Fin k, (1 + x (oddShiftEmb (2 * m + 1) k (by omega) j))) =
        ∏ j ∈ Finset.range k,
          (1 + x ⟨(2 * j + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩) := by
    refine Finset.prod_bij (fun (j : Fin k) _ ↦ j.1) (fun j _ ↦ Finset.mem_range.mpr j.2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ ?_
    congr 2
    ext
    exact (Nat.mod_eq_of_lt (by omega : 2 * j.1 + 1 < 2 * m + 1)).symm
  rw [hprod_eq, gamma_two_mul_apply]
  congr 1
  · congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : 2 * k < 2 * m + 1)]
  · simp only [zero_add]

/-- Algebraic degree formula for linear combinations of $\gamma_0, \gamma_2, \dots, \gamma_{n-1}$
when `n` is odd. -/
theorem vecAlgebraicDegree_sum_gamma_of_odd {n : ℕ} (hn : Odd n)
    (c : Fin ((n + 1) / 2) → ZMod 2) (hc : c ≠ 0) :
    vecAlgebraicDegree (∑ k : Fin ((n + 1) / 2), c k • gamma n (2 * k.val)) =
      (Finset.univ.filter fun k : Fin ((n + 1) / 2) ↦ c k ≠ 0).sup fun k ↦ k.val + 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hn0 : 0 < 2 * m + 1 := by omega
  have hkm : ∀ k : Fin ((2 * m + 1 + 1) / 2), k.val ≤ m := fun k ↦ by omega
  let S := Finset.univ.filter fun k : Fin ((2 * m + 1 + 1) / 2) ↦ c k ≠ 0
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hc
    ext k
    by_contra hck
    have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
    rw [hne] at this
    exact Finset.notMem_empty k this
  let P : MvPolynomial (Fin (2 * m + 1)) (ZMod 2) :=
    ∑ k ∈ S, gammaCoordPolyOdd m k.val (hkm k)
  have hP_ml : IsMultilinearPoly P := by
    intro mon hmon i
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hmon) with ⟨k, _, hmk⟩
    exact isMultilinearPoly_indicatorProdPoly (head_notMem_oddFinsetOdd m k.val (hkm k))
      mon hmk i
  have hP_eval : ∀ x : Fin (2 * m + 1) → ZMod 2,
      MvPolynomial.eval x P =
        (∑ k : Fin ((2 * m + 1 + 1) / 2), c k • gamma (2 * m + 1) (2 * k.val)) x ⟨0, hn0⟩ := by
    intro x
    simp only [P, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsub : (∑ k ∈ S, c k * gamma (2 * m + 1) (2 * k.val) x ⟨0, hn0⟩) =
        ∑ k : Fin ((2 * m + 1 + 1) / 2), c k * gamma (2 * m + 1) (2 * k.val) x ⟨0, hn0⟩ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      have hck0 : c k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hck0, zero_mul]
    rw [← hsub]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne := (Finset.mem_filter.mp hk).2
    have hck1 : c k = 1 := by
      generalize h : c k = b
      fin_cases b
      · exact absurd h hne
      · rfl
    rw [hck1, one_mul, eval_gammaCoordPolyOdd m k.val (hkm k) x]
  have hshift : ∀ x : Fin (2 * m + 1) → ZMod 2,
      (∑ k : Fin ((2 * m + 1 + 1) / 2), c k • gamma (2 * m + 1) (2 * k.val))
          (shiftLeft (2 * m + 1) x) =
        shiftLeft (2 * m + 1)
          ((∑ k : Fin ((2 * m + 1 + 1) / 2), c k • gamma (2 * m + 1) (2 * k.val)) x) := by
    intro x
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shiftLeft_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← shiftLeft_gamma, shiftLeft_apply]
  rw [vecAlgebraicDegree_eq_coord_zero_of_shiftInvariant hn0 _ hshift,
    algebraicDegree_eq_totalDegree_of_isMultilinearPoly hP_ml hP_eval]
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun mon hmon ↦ ?_
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hmon) with ⟨k, hkS, hmk⟩
    have hle : mon.sum (fun _ e ↦ e) ≤ (gammaCoordPolyOdd m k.val (hkm k)).totalDegree :=
      Finset.le_sup (f := fun m' : Fin (2 * m + 1) →₀ ℕ ↦ m'.sum fun _ e ↦ e) hmk
    rw [gammaCoordPolyOdd,
      totalDegree_indicatorProdPoly (head_notMem_oddFinsetOdd m k.val (hkm k)),
      card_oddFinsetOdd] at hle
    exact hle.trans (Finset.le_sup (f := fun k' : Fin ((2 * m + 1 + 1) / 2) ↦ k'.val + 1) hkS)
  · obtain ⟨k₀, hk₀S, hk₀eq⟩ := Finset.exists_mem_eq_sup S hS
      (fun k : Fin ((2 * m + 1 + 1) / 2) ↦ k.val + 1)
    rw [hk₀eq]
    let m₀ := monomOfSet (⟨2 * k₀.val, by omega⟩ : Fin (2 * m + 1))
      (oddFinsetOdd m k₀.val (hkm k₀))
    have hm₀_deg : m₀.sum (fun _ e ↦ e) = k₀.val + 1 := by
      rw [monomOfSet_degree (head_notMem_oddFinsetOdd m k₀.val (hkm k₀)) le_rfl,
        card_oddFinsetOdd]
    have hm₀_supp : m₀ ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.sum_eq_single k₀]
      · rw [← MvPolynomial.mem_support_iff, gammaCoordPolyOdd,
          mem_support_indicatorProdPoly_iff (head_notMem_oddFinsetOdd m k₀.val (hkm k₀))]
        exact ⟨oddFinsetOdd m k₀.val (hkm k₀), Finset.mem_powerset.mpr le_rfl, rfl⟩
      · intro k hkS hkne
        rw [← MvPolynomial.notMem_support_iff]
        intro hmem
        have hdeg_le : m₀.sum (fun _ e ↦ e) ≤ (gammaCoordPolyOdd m k.val (hkm k)).totalDegree :=
          Finset.le_sup (f := fun m' : Fin (2 * m + 1) →₀ ℕ ↦ m'.sum fun _ e ↦ e) hmem
        rw [gammaCoordPolyOdd,
          totalDegree_indicatorProdPoly (head_notMem_oddFinsetOdd m k.val (hkm k)),
          card_oddFinsetOdd, hm₀_deg] at hdeg_le
        have hdeg_ge : k.val + 1 ≤ k₀.val + 1 := by
          rw [← hk₀eq]
          exact Finset.le_sup (f := fun k' : Fin ((2 * m + 1 + 1) / 2) ↦ k'.val + 1) hkS
        exact hkne (Fin.ext (by omega))
      · intro hnot
        exact absurd hk₀S hnot
    exact hm₀_deg ▸
      Finset.le_sup (f := fun m' : Fin (2 * m + 1) →₀ ℕ ↦ m'.sum fun _ e ↦ e) hm₀_supp

/-- For odd $n \ge 1$, the $(n+1)/2$ functions $\gamma_0, \gamma_2, \dots, \gamma_{n-1}$ are
linearly independent over $\mathbb{F}_2$. -/
theorem gamma_linearIndependent_of_odd {n : ℕ} (hn : Odd n) :
    LinearIndependent (ZMod 2) (fun k : Fin ((n + 1) / 2) ↦ gamma n (2 * k.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum k
  by_contra hck
  have hc0 : c ≠ 0 := fun h ↦ hck (by simp [h])
  have hdeg := vecAlgebraicDegree_sum_gamma_of_odd hn c hc0
  have hsum' : (∑ i : Fin ((n + 1) / 2), c i • gamma n (2 * i.val)) = 0 := by
    simpa [Finset.univ] using hsum
  rw [hsum', vecAlgebraicDegree_zero] at hdeg
  have hkmem : k ∈ Finset.univ.filter (fun i : Fin ((n + 1) / 2) ↦ c i ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
  have hle : k.val + 1 ≤ 0 := hdeg ▸
    Finset.le_sup (f := fun i : Fin ((n + 1) / 2) ↦ i.val + 1) hkmem
  omega

/-- For odd $n \ge 1$, `vecAlgebraicDegree (gamma n (2 * k))` is `k + 1` for `k < (n + 1) / 2`
and `0` for `(n + 1) / 2 ≤ k`. -/
theorem vecAlgebraicDegree_gamma_of_odd {n : ℕ} (hn : Odd n) (k : ℕ) :
    vecAlgebraicDegree (gamma n (2 * k)) =
      if k < (n + 1) / 2 then k + 1 else 0 := by
  split_ifs with hlt
  · let k₀ : Fin ((n + 1) / 2) := ⟨k, hlt⟩
    let c : Fin ((n + 1) / 2) → ZMod 2 := fun i ↦ if i = k₀ then 1 else 0
    have hc : c ≠ 0 := fun h ↦ by
      have : c k₀ = 0 := congrFun h k₀
      simp [c] at this
    have hsum : (∑ i : Fin ((n + 1) / 2), c i • gamma n (2 * i.val)) = gamma n (2 * k) := by
      rw [Finset.sum_eq_single k₀
        (fun i _ hi ↦ by simp [c, hi])
        (fun h ↦ absurd (Finset.mem_univ k₀) h)]
      simp [c, k₀]
    have hdeg := vecAlgebraicDegree_sum_gamma_of_odd hn c hc
    rw [hsum] at hdeg
    have hfilt : (Finset.univ.filter fun i : Fin ((n + 1) / 2) ↦ c i ≠ 0) = {k₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c]
      split_ifs with hik <;> simp [hik]
    rw [hfilt, Finset.sup_singleton] at hdeg
    exact hdeg
  · rw [gamma_eq_zero_of_odd hn (Nat.le_of_not_lt hlt), vecAlgebraicDegree_zero]

/-- On $\mathbb{F}_2^7$, $\gamma_0, \gamma_2, \gamma_4,
\gamma_6$ have distinct algebraic degrees $1, 2, 3, 4$, whereas on $\mathbb{F}_2^6$,
$\gamma_6$ and $\gamma_{12}$ both have algebraic degree $4$. -/
theorem example1_degrees :
    (∀ k < 4, vecAlgebraicDegree (gamma 7 (2 * k)) = k + 1) ∧
    vecAlgebraicDegree (gamma 6 6) = 4 ∧
    vecAlgebraicDegree (gamma 6 12) = 4 := by
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · rw [vecAlgebraicDegree_gamma_of_odd (by decide : Odd 7) k, ite_eq_left (by omega)]
  · rw [show (6 : ℕ) = 2 * 3 from rfl,
      vecAlgebraicDegree_gamma_of_even (by decide : Even 6) (by decide) 3,
      ite_eq_left (by decide)]
  · rw [show (12 : ℕ) = 2 * 6 from rfl,
      vecAlgebraicDegree_gamma_of_even (by decide : Even 6) (by decide) 6,
      ite_eq_right (by decide)]

end OddTheory

/-! ### Kernel of `evalGammas` and `𝔽_2`-Linear Equivalences `ψ` and `φ` -/

section ResidueEquiv

private lemma evalGammas_mul_mod_poly_eq_zero {n : ℕ} (hn : Even n) (Q : (ZMod 2)[X]) :
    evalGammas n (Q * (X ^ n + X ^ (n / 2))) = 0 := by
  rw [as_sum_support_C_mul_X_pow Q, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hterm : (C (Q.coeff r) * X ^ r) * (X ^ n + X ^ (n / 2)) =
      Q.coeff r • (X ^ (n + r) + X ^ (n / 2 + r)) := by
    rw [← smul_eq_C_mul, smul_mul_assoc, mul_add, ← pow_add, ← pow_add, add_comm r n,
      add_comm r (n / 2)]
  rw [hterm, map_smul, map_add, evalGammas_X_pow, evalGammas_X_pow]
  have heq : gamma n (2 * (n + r)) = gamma n (2 * (n / 2 + r)) := by
    have h1 := gamma_two_mul_eq_sub hn (by omega : n ≤ n + r)
    rwa [show 2 * (n + r) - n = 2 * (n / 2 + r) by obtain ⟨m, rfl⟩ := hn; omega] at h1
  rw [heq]
  ext x i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply]
  rw [zmod2_add_self, mul_zero]

lemma monic_mod_poly {n : ℕ} (hn2 : 2 ≤ n) :
    (X ^ n + X ^ (n / 2) : (ZMod 2)[X]).Monic := by
  have hlt : n / 2 < n := by omega
  have hdeg : (X ^ n + X ^ (n / 2) : (ZMod 2)[X]).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow n
    · simp [hlt]
  rw [Monic, leadingCoeff, hdeg, coeff_add, coeff_X_pow_self, coeff_X_pow, ite_eq_right hlt.ne',
    add_zero]

lemma natDegree_mod_poly {n : ℕ} (hn2 : 2 ≤ n) :
    (X ^ n + X ^ (n / 2) : (ZMod 2)[X]).natDegree = n := by
  have hlt : n / 2 < n := by omega
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow n
  · simp [hlt]

/-- Fundamental kernel equivalence for `Even n` with `0 < n`:
`evalGammas n F = evalGammas n G ↔ rQuotMk n F = rQuotMk n G`. -/
theorem evalGammas_eq_iff_rQuotMk_eq {n : ℕ} (hn : Even n) (hn0 : 0 < n) (F G : (ZMod 2)[X]) :
    evalGammas n F = evalGammas n G ↔ rQuotMk n F = rQuotMk n G := by
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have hdiff : ∀ H : (ZMod 2)[X], evalGammas n H = 0 ↔ rQuotMk n H = 0 := by
    intro H
    let P : (ZMod 2)[X] := X ^ n + X ^ (n / 2)
    have hP_monic : P.Monic := monic_mod_poly hn2
    have hP_deg : P.natDegree = n := natDegree_mod_poly hn2
    have hP_ne_one : P ≠ 1 := fun h ↦ by
      have := congrArg natDegree h
      simp [hP_deg] at this
      omega
    let R := H %ₘ P
    have hdiv : H = P * (H /ₘ P) + R := by rw [add_comm, modByMonic_add_div H P]
    have heval_eq : evalGammas n H = evalGammas n R := by
      conv_lhs => rw [hdiv, mul_comm P _, map_add, evalGammas_mul_mod_poly_eq_zero hn, zero_add]
    have hquot_eq : rQuotMk n H = rQuotMk n R := by
      conv_lhs => rw [hdiv, map_add, map_mul]
      have hP0 : rQuotMk n P = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hP0, zero_mul, zero_add]
    rw [heval_eq, hquot_eq]
    have hR_lt : ∀ i ∈ R.support, i < n := fun i hi ↦
      (le_natDegree_of_mem_supp i hi).trans_lt
        (hP_deg ▸ natDegree_modByMonic_lt H hP_monic hP_ne_one)
    have hR_sum : evalGammas n R = ∑ k : Fin n, R.coeff k.val • gamma n (2 * k.val) := by
      rw [evalGammas_eq_sum_range n hR_lt, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hi)]
    constructor
    · intro hR_eval
      rw [hR_sum] at hR_eval
      have hcoeff0 : ∀ k : Fin n, R.coeff k.val = 0 :=
        (Fintype.linearIndependent_iff.mp (gamma_linearIndependent_of_even hn))
          (fun k : Fin n ↦ R.coeff k.val) hR_eval
      have hR_zero : R = 0 := by
        ext i
        by_cases hin : i < n
        · exact hcoeff0 ⟨i, hin⟩
        · exact notMem_support_iff.mp fun hi ↦ hin (hR_lt i hi)
      rw [hR_zero, map_zero]
    · intro hR_quot
      have hmem : R ∈ Ideal.span ({P} : Set (ZMod 2)[X]) :=
        Ideal.Quotient.eq_zero_iff_mem.mp hR_quot
      rcases Ideal.mem_span_singleton.mp hmem with ⟨Q, hQ⟩
      have hzero_rem : R = 0 := by
        by_contra hR0
        have hQ0 : Q ≠ 0 := fun h ↦ hR0 (by simp [hQ, h])
        have hdeg_le : R.natDegree < n :=
          hP_deg ▸ natDegree_modByMonic_lt H hP_monic hP_ne_one
        have hdeg_ge : n ≤ (P * Q).natDegree := by
          rw [hP_monic.natDegree_mul' hQ0, hP_deg]
          omega
        rw [← hQ] at hdeg_ge
        omega
      rw [hzero_rem, map_zero]
  rw [← sub_eq_zero, ← map_sub, hdiff (F - G), map_sub, sub_eq_zero]

/-- The well-defined $\mathbb{F}_2$-linear map $\psi : \mathcal{R}_n \to \Gamma_n$ for `Even n`. -/
noncomputable def psiLinearMap {n : ℕ} (hn : Even n) :
    RQuot n →ₗ[ZMod 2] GammaSubspace n :=
  let I : Ideal (ZMod 2)[X] := Ideal.span ({X ^ n + X ^ (n / 2)} : Set (ZMod 2)[X])
  let f : (ZMod 2)[X] →ₗ[ZMod 2] GammaSubspace n :=
    { toFun := fun F ↦ ⟨evalGammas n F, evalGammas_mem_gammaSubspace n F⟩
      map_add' := fun F G ↦ by ext x i; simp
      map_smul' := fun c F ↦ by ext x i; simp }
  have hker : I.restrictScalars (ZMod 2) ≤ LinearMap.ker f := by
    intro F hF
    change F ∈ I at hF
    rw [Ideal.mem_span_singleton] at hF
    rcases hF with ⟨Q, hQ⟩
    rw [LinearMap.mem_ker]
    ext x i
    change evalGammas n F x i = 0
    rw [hQ, mul_comm, evalGammas_mul_mod_poly_eq_zero hn]
    rfl
  ((I.restrictScalars (ZMod 2)).liftQ f hker).comp
    (Submodule.Quotient.restrictScalarsEquiv (ZMod 2) I).symm.toLinearMap

@[simp] lemma psiLinearMap_rQuotMk {n : ℕ} (hn : Even n) (F : (ZMod 2)[X]) :
    psiLinearMap hn (rQuotMk n F) = ⟨evalGammas n F, evalGammas_mem_gammaSubspace n F⟩ :=
  rfl

/-- The $\mathbb{F}_2$-linear equivalence $\psi : \mathcal{R}_n \simeqₗ[\mathbb{F}_2] \Gamma_n$
for `Even n` with `0 < n`. -/
noncomputable def psiLinearEquiv {n : ℕ} (hn : Even n) (hn0 : 0 < n) :
    RQuot n ≃ₗ[ZMod 2] GammaSubspace n :=
  LinearEquiv.ofBijective (psiLinearMap hn)
    ⟨fun r s hrs ↦ by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective s
      have hfg : evalGammas n F = evalGammas n G := congrArg Subtype.val hrs
      exact (evalGammas_eq_iff_rQuotMk_eq hn hn0 F G).mp hfg,
     fun ⟨f, hf⟩ ↦ by
      have hsurj : ∀ u ∈ GammaSubspace n,
          ∃ a : RQuot n, (psiLinearMap hn a : (Fin n → ZMod 2) → (Fin n → ZMod 2)) = u := by
        intro u hu
        rw [gammaSubspace_def] at hu
        induction hu using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨k, rfl⟩
          exact ⟨rQuotMk n (X ^ k), evalGammas_X_pow n k⟩
        | zero =>
          exact ⟨0, by simp⟩
        | add u v _ _ ihu ihv =>
          rcases ihu with ⟨ru, hru⟩
          rcases ihv with ⟨rv, hrv⟩
          exact ⟨ru + rv, by simp [hru, hrv]⟩
        | smul c u _ ihu =>
          rcases ihu with ⟨ru, hru⟩
          exact ⟨c • ru, by simp [hru]⟩
      rcases hsurj f hf with ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩⟩

/-- The inverse $\mathbb{F}_2$-linear equivalence $\varphi : \Gamma_n \simeqₗ[\mathbb{F}_2]
\mathcal{R}_n$ for `Even n` with `0 < n`. -/
noncomputable def phiLinearEquiv {n : ℕ} (hn : Even n) (hn0 : 0 < n) :
    GammaSubspace n ≃ₗ[ZMod 2] RQuot n :=
  (psiLinearEquiv hn hn0).symm

@[simp] lemma phiLinearEquiv_evalGammas {n : ℕ} (hn : Even n) (hn0 : 0 < n) (F : (ZMod 2)[X]) :
    phiLinearEquiv hn hn0 ⟨evalGammas n F, evalGammas_mem_gammaSubspace n F⟩ = rQuotMk n F :=
  (psiLinearEquiv hn hn0).symm_apply_apply (rQuotMk n F)

end ResidueEquiv

end Papers.arxiv_2509_24839
