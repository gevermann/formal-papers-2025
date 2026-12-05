module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Order.PiLex
public import Papers.arxiv_2505_03101.CantorBasis

import PaperLib.Data.Nat.BinaryProduct
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Induced Lexicographic Order, Frobenius Shifts, and Power Bases over $\mathrm{GF}(2^{2^L})$

This module develops the induced lexicographic ordering $\varpi_0 < \varpi_1 < \dots$, Frobenius
shift identities, and top-element power bases for Cantor bases over $\mathrm{GF}(2^{2^L})$ from
Sections 2 and 5 of Chunlei Liu, "Multiplication of polynomials over the binary field"
(`arXiv:2505.03101`):

1. **Induced lexicographic order (`varpi`, `msbBitsOrderIso`, `cantorCoords`, `cantorLT`)**:
   $\varpi_u = \sum_r u_r \beta(r)$ establishes a bijection between $\{0, \dots, 2^m - 1\}$ and
   $W_m$, realizes the MSB-first lexicographic order isomorphism with $\mathrm{Fin}(2^{2^L})$, and
   splits along dyadic shifts (`varpi_add_mul_two_pow`).
2. **Frobenius action on $\varpi$ (`frobDiff_two_pow_varpi`, `eval_mechanism_shift_eq`)**:
   $\varpi_{j \cdot 2^{2^r}}^{2^{2^r}} - \varpi_{j \cdot 2^{2^r}} = \varpi_j$, yielding the shift
   identity $(a + \varpi_{j \cdot 2^s} + \varpi_i)^{2^s} - (a + \varpi_{j \cdot 2^s} + \varpi_i) =
   b + \varpi_j$ for the evaluation mechanism.
3. **Power basis of the top element (`cantorTop`, `IsCantorBasis.cantorTopPowerBasis`)**:
   $\beta_{\mathrm{top}} = \beta(2^L - 1)$ generates $\mathrm{GF}(2^{2^L})$ over $\mathbb{F}_2$,
   has irreducible monic minimal polynomial of degree $2^L$, and produces the explicit power basis
   $(1, \beta_{\mathrm{top}}, \dots, \beta_{\mathrm{top}}^{2^L - 1})$ (`IsCantorBasis.powerBasis`).

## Source correspondence

* Section 2 (induced order $\varpi_u$ and Lemma 2.2 evaluation shift identity): `varpi`,
  `varpi_lt_two_pow_mem_W`, `varpi_injOn`, `msbBitsOrderIso`, `cantorCoords`, `cantorLT`,
  `cantorLT_varpi_iff`, `varpi_add_mul_two_pow`, `frobDiff_two_pow_varpi`,
  `eval_mechanism_shift_eq`, `eval_mechanism_varpi_eq`.
* Section 5 (power basis in $\beta_{2^L}$): `cantorTop`, `IsCantorBasis.adjoin_cantorTop_eq_top`,
  `IsCantorBasis.algebra_adjoin_cantorTop_eq_top`, `IsCantorBasis.natDegree_minpoly_cantorTop`,
  `monic_minpoly_cantorTop`, `irreducible_minpoly_cantorTop`,
  `IsCantorBasis.cantorTopPowerBasis`, `IsCantorBasis.powerBasis`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03101

/-- For every $n > 1$, $2^{\lceil \log_2 n \rceil - 1} < n$. -/
theorem two_pow_pred_clog_lt_self {n : ℕ} (hn : 1 < n) :
    2 ^ (Nat.clog 2 n - 1) < n := by
  have hcpos : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two hn
  by_contra hle
  have hle' : n ≤ 2 ^ (Nat.clog 2 n - 1) := Nat.not_lt.mp hle
  have hmono := Nat.clog_mono_right 2 hle'
  rw [Nat.clog_pow 2 (Nat.clog 2 n - 1) one_lt_two] at hmono
  omega

private lemma zmod_two_eq_zero_or_one' (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

private lemma fin_two_eq_zero_or_one' (c : Fin 2) : c = 0 ∨ c = 1 := by revert c; decide

/-! ### 1. The Induced Order $\varpi_u$ and Lexicographic Order Isomorphism -/

/-- The element $\varpi_u \in \mathrm{GF}(2^{2^L})$ indexed by the binary digits of
$u \in \mathbb{N}$ with respect to a basis $\beta$:
$\varpi_u = \sum_{r = 0}^{2^L - 1} u_r \beta(r)$. -/
noncomputable def varpi (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (u : ℕ) : GF2Pow L :=
  ∑ r : Fin (2 ^ L), if u.testBit (r : ℕ) then β r else 0

/-- Definitional unfolding of `varpi`. -/
theorem varpi_def (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (u : ℕ) :
    varpi L β u = ∑ r : Fin (2 ^ L), if u.testBit (r : ℕ) then β r else 0 := rfl

/-- Linear-combination expansion of `varpi L β u` over $\mathbb{F}_2$. -/
theorem varpi_eq_sum_smul (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (u : ℕ) :
    varpi L β u =
      ∑ r : Fin (2 ^ L), (if u.testBit (r : ℕ) then (1 : ZMod 2) else 0) • β r := by
  rw [varpi_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

/-- At $u = 0$, $\varpi_0 = 0$. -/
@[simp]
theorem varpi_zero (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) : varpi L β 0 = 0 := by
  simp [varpi_def]

/-- For any Cantor basis (or any tuple with $\beta(0) = 1$), $\varpi_1 = 1$. -/
theorem varpi_one {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) :
    varpi L β 1 = 1 := by
  let i0 : Fin (2 ^ L) := ⟨0, Nat.two_pow_pos L⟩
  rw [varpi_def, Finset.sum_eq_single i0]
  · have hbit : (1 : ℕ).testBit (i0 : ℕ) = true := by dsimp [i0]; decide
    rw [hbit, ite_eq_left rfl]
    exact hβ.zero_eq_one
  · intro r _ hr
    have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
    have hbit : (1 : ℕ).testBit (r : ℕ) = false :=
      Nat.testBit_eq_false_of_lt (Nat.one_lt_pow hr0 one_lt_two)
    rw [hbit]
    rfl
  · intro hr
    exact False.elim (hr (Finset.mem_univ i0))

/-- For every $u < 2^m$, $\varpi_u \in W_m$. -/
theorem varpi_lt_two_pow_mem_W {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) {m u : ℕ}
    (hu : u < 2 ^ m) : varpi L β u ∈ W L β m := by
  rw [varpi_def]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  by_cases hbit : u.testBit (r : ℕ)
  · rw [ite_eq_left hbit]
    have hpow : 2 ^ (r : ℕ) ≤ u := Nat.ge_two_pow_of_testBit hbit
    have hrm : (r : ℕ) < m :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_le_of_lt hpow hu)
    exact mem_W_of_lt β hrm
  · rw [ite_eq_right hbit]
    exact Submodule.zero_mem _

/-- Every element of $W_m$ ($m \le 2^L$) equals $\varpi_u$ for a unique natural number $u < 2^m$. -/
theorem existsUnique_varpi_eq_of_mem_W {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) {m : ℕ} (hm : m ≤ 2 ^ L) {x : GF2Pow L} (hx : x ∈ W L β m) :
    ∃! u : ℕ, u < 2 ^ m ∧ varpi L β u = x := by
  rw [W_def, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  let J : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ c ⟨⟨j.1, lt_of_lt_of_le j.isLt hm⟩, j.isLt⟩ = 1
  let u : ℕ := ∑ j ∈ J, 2 ^ (j : ℕ)
  have hu_lt : u < 2 ^ m := Nat.sum_fin_two_pow_lt J
  have hbit_u : ∀ r : Fin (2 ^ L), u.testBit (r : ℕ) =
      if hrm : (r : ℕ) < m then decide (⟨(r : ℕ), hrm⟩ ∈ J) else false := by
    intro r
    by_cases hrm : (r : ℕ) < m
    · rw [dite_eq_left hrm]
      exact Nat.testBit_sum_fin_two_pow J ⟨(r : ℕ), hrm⟩
    · rw [dite_eq_right hrm]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu_lt
        (Nat.pow_le_pow_right two_pos (not_lt.mp hrm)))
  have hvar : varpi L β u = x := by
    rw [varpi_def, ← hc]
    let e : {j : Fin (2 ^ L) // (j : ℕ) < m} ≃ Fin m :=
      { toFun j := ⟨j.1.1, j.2⟩
        invFun k := ⟨⟨k.1, lt_of_lt_of_le k.2 hm⟩, k.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have hrhs : ∑ j : {j : Fin (2 ^ L) // (j : ℕ) < m}, c j • β j.1 =
        ∑ k : Fin m, c ⟨⟨k.1, lt_of_lt_of_le k.2 hm⟩, k.2⟩ • β ⟨k.1, lt_of_lt_of_le k.2 hm⟩ :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hrhs]
    have hlhs : ∑ r : Fin (2 ^ L), (if u.testBit (r : ℕ) then β r else 0) =
        ∑ k : Fin m, (if u.testBit (k : ℕ) then β ⟨k.1, lt_of_lt_of_le k.2 hm⟩ else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 ^ L) ↦ (r : ℕ) < m)]
      have hhi : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ L) ↦ ¬ (r : ℕ) < m),
          (if u.testBit (r : ℕ) then β r else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot := (Finset.mem_filter.mp hr).2
        have hrf : u.testBit (r : ℕ) = false := by
          rw [hbit_u r, dite_eq_right hnot]
        rw [hrf]
        rfl
      rw [hhi, add_zero]
      refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
        (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hlhs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkbit : u.testBit (k : ℕ) = decide (k ∈ J) := by
      have hk_lt : (⟨k.1, lt_of_lt_of_le k.2 hm⟩ : Fin (2 ^ L)).val < m := k.2
      have h0 := hbit_u ⟨k.1, lt_of_lt_of_le k.2 hm⟩
      rw [dite_eq_left hk_lt] at h0
      exact h0
    rw [hkbit]
    rcases zmod_two_eq_zero_or_one' (c ⟨⟨k.1, lt_of_lt_of_le k.2 hm⟩, k.2⟩) with hc0 | hc1
    · have hnot : k ∉ J := by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hc0]
        exact zero_ne_one
      simp [hnot, hc0]
    · have hmem : k ∈ J := by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc1
      simp [hmem, hc1]
  refine ⟨u, ⟨hu_lt, hvar⟩, ?_⟩
  intro v ⟨hv_lt, hv_eq⟩
  have hsum : varpi L β v = varpi L β u := hv_eq.trans hvar.symm
  rw [varpi_eq_sum_smul, varpi_eq_sum_smul] at hsum
  have hcoeff := Fintype.linearIndependent_iff.mp hβ.linearIndependent
    (fun r ↦ (if v.testBit (r : ℕ) then (1 : ZMod 2) else 0) -
      (if u.testBit (r : ℕ) then (1 : ZMod 2) else 0)) (by
      simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hsum)
  refine Nat.eq_of_testBit_eq fun r ↦ ?_
  by_cases hr : r < 2 ^ L
  · have hcr := hcoeff ⟨r, hr⟩
    rw [sub_eq_zero] at hcr
    cases hvb : v.testBit r <;> cases hub : u.testBit r <;> simp_all
  · have h2 : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (le_trans hm (not_lt.mp hr))
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv_lt h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu_lt h2)]

/-- Characterization of $W_m$ ($m \le 2^L$) as $\{\varpi_u : u < 2^m\}$. -/
theorem mem_W_iff_exists_varpi {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hm : m ≤ 2 ^ L) (x : GF2Pow L) :
    x ∈ W L β m ↔ ∃ u < 2 ^ m, varpi L β u = x := by
  constructor
  · intro hx
    obtain ⟨u, hu, _⟩ := existsUnique_varpi_eq_of_mem_W hβ hm hx
    exact ⟨u, hu⟩
  · rintro ⟨u, hu, rfl⟩
    exact varpi_lt_two_pow_mem_W β hu

/-- `varpi L β` is injective on $\{u \in \mathbb{N} \mid u < 2^{2^L}\}$. -/
theorem varpi_injOn {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) :
    Set.InjOn (varpi L β) {u : ℕ | u < 2 ^ (2 ^ L)} := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hx : varpi L β u₁ ∈ W L β (2 ^ L) := varpi_lt_two_pow_mem_W β hu₁
  obtain ⟨u, _, huniq⟩ := existsUnique_varpi_eq_of_mem_W hβ le_rfl hx
  exact (huniq u₁ ⟨hu₁, rfl⟩).trans (huniq u₂ ⟨hu₂, heq.symm⟩).symm

private lemma testBit_mul_two_pow_lt {j s r : ℕ} (hrs : r < s) :
    (j * 2 ^ s).testBit r = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hs : s = (s - r) + r := (Nat.sub_add_cancel hrs.le).symm
  rw [hs, pow_add, ← mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos r)]
  have hdvd : 2 ∣ j * 2 ^ (s - r) :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.sub_pos_of_lt hrs).ne') j
  simp [Nat.one_and_eq_mod_two, Nat.mod_eq_zero_of_dvd hdvd]

private lemma testBit_mul_two_pow_add {j s k : ℕ} :
    (j * 2 ^ s).testBit (s + k) = j.testBit k := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

private lemma testBit_add_mul_two_pow_lt {i j s r : ℕ} (hrs : r < s) :
    (i + j * 2 ^ s).testBit r = i.testBit r := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hs : s = (s - r) + r := (Nat.sub_add_cancel hrs.le).symm
  rw [hs, pow_add, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
  have heven : 2 ∣ j * 2 ^ (s - r) :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.sub_pos_of_lt hrs).ne') j
  simp [Nat.one_and_eq_mod_two, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven]

private lemma testBit_add_mul_two_pow_ge {i j s k : ℕ} (hi : i < 2 ^ s) :
    (i + j * 2 ^ s).testBit (s + k) = j.testBit k := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
    Nat.div_eq_of_lt hi, zero_add]

/-- Dyadic splitting of $\varpi$: for $i < 2^s$,
$\varpi_{i + j \cdot 2^s} = \varpi_i + \varpi_{j \cdot 2^s}$. -/
theorem varpi_add_mul_two_pow {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) {s i : ℕ} (hi : i < 2 ^ s)
    (j : ℕ) :
    varpi L β (i + j * 2 ^ s) = varpi L β i + varpi L β (j * 2 ^ s) := by
  rw [varpi_def, varpi_def, varpi_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrs : (r : ℕ) < s
  · rw [testBit_add_mul_two_pow_lt hrs, testBit_mul_two_pow_lt hrs]
    simp
  · have hsr : s ≤ (r : ℕ) := not_lt.mp hrs
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsr
    have hir : i.testBit (r : ℕ) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right two_pos hsr))
    rw [hk, testBit_add_mul_two_pow_ge hi, testBit_mul_two_pow_add, ← hk, hir]
    simp

/-- Order isomorphism between `Fin (2 ^ n)` and `Lex (Fin n → Fin 2)` in MSB-first lexicographic
order (coordinate `0` corresponds to bit `n - 1`, down to coordinate `n - 1` for bit `0`). -/
def msbBitsOrderIso (n : ℕ) : Fin (2 ^ n) ≃o Lex (Fin n → Fin 2) where
  toFun u := toLex fun k : Fin n ↦ if (u : ℕ).testBit (k.rev : ℕ) then 1 else 0
  invFun f := ⟨∑ k : Fin n, if ofLex f k = 1 then 2 ^ (k.rev : ℕ) else 0, by
    let J : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ ofLex f r.rev = 1
    have hsum : ∑ k : Fin n, (if ofLex f k = 1 then 2 ^ (k.rev : ℕ) else 0) =
        ∑ r ∈ J, 2 ^ (r : ℕ) := by
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun k ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [hsum]
    exact Nat.sum_fin_two_pow_lt J⟩
  left_inv u := by
    apply Fin.ext
    change (∑ k : Fin n,
      if (if (u : ℕ).testBit (k.rev : ℕ) then (1 : Fin 2) else 0) = 1
        then 2 ^ (k.rev : ℕ) else 0) = (u : ℕ)
    have hrev : ∑ k : Fin n,
        (if (if (u : ℕ).testBit (k.rev : ℕ) then (1 : Fin 2) else 0) = 1
          then 2 ^ (k.rev : ℕ) else 0) =
        ∑ r : Fin n, if (u : ℕ).testBit (r : ℕ) then 2 ^ (r : ℕ) else 0 := by
      refine Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun k ↦ ?_
      simp only [Fin.revPerm_apply]
      cases (u : ℕ).testBit (k.rev : ℕ) <;> simp
    rw [hrev]
    exact Nat.sum_univ_ite_testBit_two_pow u.isLt
  right_inv f := by
    apply ofLex.injective
    funext k
    change (if (∑ l : Fin n, if ofLex f l = 1 then 2 ^ (l.rev : ℕ) else 0).testBit (k.rev : ℕ)
      then (1 : Fin 2) else 0) = ofLex f k
    let J : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ ofLex f r.rev = 1
    have hsum : ∑ l : Fin n, (if ofLex f l = 1 then 2 ^ (l.rev : ℕ) else 0) =
        ∑ r ∈ J, 2 ^ (r : ℕ) := by
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun l ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [hsum, Nat.testBit_sum_fin_two_pow J k.rev]
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
    rcases fin_two_eq_zero_or_one' (ofLex f k) with h0 | h1
    · simp [h0]
    · simp [h1]
  map_rel_iff' {u v} := by
    let f : Fin (2 ^ n) → Lex (Fin n → Fin 2) :=
      fun x ↦ toLex fun k : Fin n ↦ if (x : ℕ).testBit (k.rev : ℕ) then 1 else 0
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Fin.ext
      refine Nat.eq_of_testBit_eq fun r ↦ ?_
      by_cases hr : r < n
      · have hk := congrArg (fun z : Lex (Fin n → Fin 2) ↦ ofLex z (⟨r, hr⟩ : Fin n).rev) hxy
        simp only [f, ofLex_toLex, Fin.rev_rev] at hk
        cases hx : (x : ℕ).testBit r <;> cases hy : (y : ℕ).testBit r <;> simp_all
      · have hpow : 2 ^ n ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (not_lt.mp hr)
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt hpow),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.isLt hpow)]
    have hrev_lt : ∀ x y : Fin (2 ^ n), f x < f y → x < y := by
      rintro x y ⟨k, hk_eq, hk_lt⟩
      change (x : ℕ) < (y : ℕ)
      change (if (x : ℕ).testBit (k.rev : ℕ) then (1 : Fin 2) else 0) <
        (if (y : ℕ).testBit (k.rev : ℕ) then (1 : Fin 2) else 0) at hk_lt
      have hxb : (x : ℕ).testBit (k.rev : ℕ) = false := by
        cases h : (x : ℕ).testBit (k.rev : ℕ)
        · rfl
        · rw [h] at hk_lt
          simp only [↓reduceIte] at hk_lt
          have h1 : ∀ a : Fin 2, ¬ ((1 : Fin 2) < a) := by decide
          exact False.elim (h1 _ hk_lt)
      have hyb : (y : ℕ).testBit (k.rev : ℕ) = true := by
        cases h : (y : ℕ).testBit (k.rev : ℕ)
        · rw [hxb, h] at hk_lt
          simp only [Bool.false_eq_true, ↓reduceIte] at hk_lt
          exact False.elim (lt_irrefl (0 : Fin 2) hk_lt)
        · rfl
      refine Nat.lt_of_testBit (k.rev : ℕ) hxb hyb fun j hj ↦ ?_
      by_cases hjn : j < n
      · let l : Fin n := (⟨j, hjn⟩ : Fin n).rev
        have hlk : l < k := by
          rw [← Fin.rev_lt_rev]
          dsimp [l]
          rw [Fin.rev_rev]
          exact hj
        have hle := hk_eq l hlk
        change (if (x : ℕ).testBit (l.rev : ℕ) then (1 : Fin 2) else 0) =
          (if (y : ℕ).testBit (l.rev : ℕ) then (1 : Fin 2) else 0) at hle
        have hlrev : (l.rev : ℕ) = j := by simp [l]
        rw [hlrev] at hle
        cases hx' : (x : ℕ).testBit j <;> cases hy' : (y : ℕ).testBit j <;> simp_all
      · have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (not_lt.mp hjn)
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt hpow),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.isLt hpow)]
    change f u ≤ f v ↔ u ≤ v
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
    constructor
    · rintro (hlt | heq)
      · exact Or.inl (hrev_lt u v hlt)
      · exact Or.inr (hinj heq)
    · rintro (huv | rfl)
      · rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
        · exact Or.inl hlt
        · exact False.elim ((ne_of_lt huv) (hinj heq))
        · exact False.elim ((lt_asymm huv) (hrev_lt v u hgt))
      · exact Or.inr rfl

/-- Evaluation of `msbBitsOrderIso n` at coordinate `k` extracts bit `k.rev` of `u`. -/
@[simp, grind =]
theorem msbBitsOrderIso_apply (n : ℕ) (u : Fin (2 ^ n)) (k : Fin n) :
    msbBitsOrderIso n u k = if (u : ℕ).testBit (k.rev : ℕ) then 1 else 0 := by
  rfl

/-- The bijection `Fin (2 ^ (2 ^ L)) ≃ GF2Pow L` induced by `varpi` for a Cantor basis. -/
noncomputable def varpiEquiv {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) :
    Fin (2 ^ (2 ^ L)) ≃ GF2Pow L :=
  let _ : Fintype (GF2Pow L) := Fintype.ofFinite (GF2Pow L)
  Equiv.ofBijective (fun u : Fin (2 ^ (2 ^ L)) ↦ varpi L β u)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun u₁ u₂ heq ↦ Fin.ext (varpi_injOn hβ u₁.isLt u₂.isLt heq),
       by rw [Fintype.card_fin, gf2Pow_fintypeCard]⟩)

/-- Pointwise evaluation of `varpiEquiv` is `varpi`. -/
@[simp, grind =]
theorem varpiEquiv_apply {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (u : Fin (2 ^ (2 ^ L))) : varpiEquiv hβ u = varpi L β u := rfl

/-- The MSB-first coordinate isomorphism `GF2Pow L ≃ Lex (Fin (2 ^ L) → Fin 2)` induced by a
Cantor basis. -/
noncomputable def cantorCoords {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) :
    GF2Pow L ≃ Lex (Fin (2 ^ L) → Fin 2) where
  toFun x := toLex fun k : Fin (2 ^ L) ↦ if hβ.basis.repr x k.rev = 1 then 1 else 0
  invFun f := ∑ k : Fin (2 ^ L), if ofLex f k = 1 then β k.rev else 0
  left_inv x := by
    have hrepr := hβ.basis.sum_repr x
    dsimp only
    simp only [ofLex_toLex]
    conv_rhs => rw [← hrepr]
    refine Fintype.sum_equiv (Fin.revPerm (n := 2 ^ L)) _ _ fun k ↦ ?_
    simp only [Fin.revPerm_apply, IsCantorBasis.basis_apply]
    rcases zmod_two_eq_zero_or_one' (hβ.basis.repr x k.rev) with hc0 | hc1
    · simp [hc0]
    · simp [hc1]
  right_inv f := by
    apply ofLex.injective
    ext k
    dsimp only
    simp only [ofLex_toLex]
    have hsum : ∑ l : Fin (2 ^ L), (if ofLex f l = 1 then β l.rev else 0) =
        ∑ r : Fin (2 ^ L), (if ofLex f r.rev = 1 then (1 : ZMod 2) else 0) • hβ.basis r := by
      refine Fintype.sum_equiv (Fin.revPerm (n := 2 ^ L)) _ _ fun l ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, IsCantorBasis.basis_apply]
      split_ifs <;> simp
    rw [hsum, map_sum, Finset.sum_apply']
    simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k.rev]
    · simp only [↓reduceIte, mul_one, Fin.rev_rev]
      rcases fin_two_eq_zero_or_one' (ofLex f k) with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro r _ hr
      rw [ite_eq_right hr, mul_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k.rev))

/-- `cantorCoords` intertwines `varpi` with `msbBitsOrderIso`. -/
theorem cantorCoords_varpi {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (u : Fin (2 ^ (2 ^ L))) :
    cantorCoords hβ (varpi L β u) = msbBitsOrderIso (2 ^ L) u := by
  apply (cantorCoords hβ).symm.injective
  rw [Equiv.symm_apply_apply]
  symm
  change (∑ k : Fin (2 ^ L),
      if ofLex (msbBitsOrderIso (2 ^ L) u) k = 1 then β k.rev else 0) = varpi L β u
  rw [varpi_def]
  refine Fintype.sum_equiv (Fin.revPerm (n := 2 ^ L)) _ _ fun k ↦ ?_
  simp only [Fin.revPerm_apply, Pi.ofLex_apply, msbBitsOrderIso_apply]
  cases (u : ℕ).testBit (k.rev : ℕ) <;> simp

/-- The strict total order on `GF2Pow L` induced by the MSB-first lexicographic order in a
Cantor basis. -/
def cantorLT {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (x y : GF2Pow L) : Prop :=
  cantorCoords hβ x < cantorCoords hβ y

/-- Definitional unfolding of `cantorLT`. -/
theorem cantorLT_def {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (x y : GF2Pow L) : cantorLT hβ x y = (cantorCoords hβ x < cantorCoords hβ y) := rfl

/-- `varpi` preserves and reflects the strict order: $\varpi_u < \varpi_v \iff u < v$. -/
theorem cantorLT_varpi_iff {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {u v : Fin (2 ^ (2 ^ L))} :
    cantorLT hβ (varpi L β u) (varpi L β v) ↔ u < v := by
  rw [cantorLT_def, cantorCoords_varpi, cantorCoords_varpi]
  exact (msbBitsOrderIso (2 ^ L)).lt_iff_lt

/-- Order isomorphism `((· < ·) on Fin (2 ^ (2 ^ L))) ≃r cantorLT hβ` realized by `varpi`. -/
noncomputable def varpiRelIso {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) :
    ((· < ·) : Fin (2 ^ (2 ^ L)) → Fin (2 ^ (2 ^ L)) → Prop) ≃r cantorLT hβ where
  toEquiv := varpiEquiv hβ
  map_rel_iff' := cantorLT_varpi_iff hβ

/-! ### 2. Frobenius Action on $\varpi$ and the Evaluation Mechanism Identity -/

/-- General Frobenius-difference shift on $\varpi$: for any $s \le 2^L$ and $j \cdot 2^s < 2^{2^L}$,
$D^{[s]}(\varpi_{j \cdot 2^s}) = \varpi_j$. -/
theorem frobDiff_iterate_varpi_mul_two_pow {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) {s j : ℕ} (hs : s ≤ 2 ^ L) (hj : j * 2 ^ s < 2 ^ (2 ^ L)) :
    frobDiff^[s] (varpi L β (j * 2 ^ s)) = varpi L β j := by
  rw [← frobDiffLinearMap_pow_apply, varpi_eq_sum_smul, map_sum]
  simp_rw [map_smul, frobDiffLinearMap_pow_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 ^ L) ↦ s ≤ (r : ℕ))]
  have hlow : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ L) ↦ ¬ s ≤ (r : ℕ)),
      (if (j * 2 ^ s).testBit (r : ℕ) then (1 : ZMod 2) else 0) •
        frobDiff^[s] (β r) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrs : (r : ℕ) < s := Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2
    rw [testBit_mul_two_pow_lt hrs]
    simp
  rw [hlow, add_zero, varpi_eq_sum_smul]
  have hj_lt : j < 2 ^ (2 ^ L - s) := by
    rw [← Nat.mul_lt_mul_right (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hs]
    exact hj
  have hzero_hi : ∀ r : Fin (2 ^ L), 2 ^ L - s ≤ (r : ℕ) →
      (if j.testBit (r : ℕ) then (1 : ZMod 2) else 0) • β r = 0 := by
    intro r hr
    have hbit : j.testBit (r : ℕ) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj_lt (Nat.pow_le_pow_right two_pos hr))
    rw [hbit]
    simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin (2 ^ L) ↦ (r : ℕ) < 2 ^ L - s)]
  have hhi_sum : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ L) ↦ ¬ (r : ℕ) < 2 ^ L - s),
      (if j.testBit (r : ℕ) then (1 : ZMod 2) else 0) • β r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ hzero_hi r (not_lt.mp (Finset.mem_filter.mp hr).2)
  rw [hhi_sum, add_zero]
  refine Finset.sum_bij (fun r hr ↦ ⟨(r : ℕ) - s, by
    have hsr : s ≤ (r : ℕ) := (Finset.mem_filter.mp hr).2
    have hrLt := r.isLt
    omega⟩) ?_ ?_ ?_ ?_
  · intro r hr
    have hsr : s ≤ (r : ℕ) := (Finset.mem_filter.mp hr).2
    have hrLt := r.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · intro r₁ hr₁ r₂ hr₂ h
    have h1 : s ≤ (r₁ : ℕ) := (Finset.mem_filter.mp hr₁).2
    have h2 : s ≤ (r₂ : ℕ) := (Finset.mem_filter.mp hr₂).2
    have hval := congrArg Fin.val h
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro k hk
    have hkLt : (k : ℕ) < 2 ^ L - s := (Finset.mem_filter.mp hk).2
    refine ⟨⟨(k : ℕ) + s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; omega⟩, ?_⟩
    apply Fin.ext
    dsimp only
    omega
  · intro r hr
    have hsr : s ≤ (r : ℕ) := (Finset.mem_filter.mp hr).2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsr
    have hbit : (j * 2 ^ s).testBit (r : ℕ) = j.testBit ((r : ℕ) - s) := by
      rw [hk, testBit_mul_two_pow_add, Nat.add_sub_cancel_left]
    rw [hbit, hβ.frobDiff_iterate r hsr]

/-- Frobenius-power identity on $\varpi$: if $s = 2^r \le 2^L$ and $j \cdot 2^s < 2^{2^L}$, then
$\varpi_{j \cdot 2^s}^{2^s} - \varpi_{j \cdot 2^s} = \varpi_j$. -/
theorem frobDiff_two_pow_varpi {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {r j : ℕ} (hs : 2 ^ r ≤ 2 ^ L) (hj : j * 2 ^ (2 ^ r) < 2 ^ (2 ^ L)) :
    (varpi L β (j * 2 ^ (2 ^ r))) ^ 2 ^ (2 ^ r) - varpi L β (j * 2 ^ (2 ^ r)) =
      varpi L β j := by
  rw [pow_two_pow_sub_eq_frobDiff_iterate]
  exact frobDiff_iterate_varpi_mul_two_pow hβ hs hj

/-- Evaluation mechanism identity: for $1 < m \le 2^L$, $l = \lceil \log_2 m \rceil$,
$s = 2^{l - 1}$, $a \in \mathrm{GF}(2^{2^L})$, $b = a^{2^s} - a$, $i < 2^s$, and $j < 2^{m - s}$,
$$(a + \varpi_{j \cdot 2^s} + \varpi_i)^{2^s} - (a + \varpi_{j \cdot 2^s} + \varpi_i) =
b + \varpi_j.$$ -/
theorem eval_mechanism_shift_eq {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hm1 : 1 < m) (hmL : m ≤ 2 ^ L) (a : GF2Pow L) {i j : ℕ}
    (hi : i < 2 ^ (2 ^ (Nat.clog 2 m - 1)))
    (hj : j < 2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) :
    let l := Nat.clog 2 m
    let s := 2 ^ (l - 1)
    let b := a ^ 2 ^ s - a
    (a + varpi L β (j * 2 ^ s) + varpi L β i) ^ 2 ^ s -
        (a + varpi L β (j * 2 ^ s) + varpi L β i) =
      b + varpi L β j := by
  dsimp only
  set l := Nat.clog 2 m
  set s := 2 ^ (l - 1)
  set b := a ^ 2 ^ s - a
  have hs_lt_m : s < m := two_pow_pred_clog_lt_self hm1
  have hs_le_L : s ≤ 2 ^ L := le_trans hs_lt_m.le hmL
  have hjs_lt : j * 2 ^ s < 2 ^ (2 ^ L) := by
    have hmul : j * 2 ^ s < 2 ^ (m - s) * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos s)
    rw [← pow_add, Nat.sub_add_cancel hs_lt_m.le] at hmul
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right two_pos hmL)
  have hwi : varpi L β i ∈ W L β s := varpi_lt_two_pow_mem_W β hi
  have hi_zero : frobDiff^[s] (varpi L β i) = 0 :=
    (mem_cantorSubspace_iff L s _).mp ((W_eq_cantorSubspace hβ s) ▸ hwi)
  have hj_eq : frobDiff^[s] (varpi L β (j * 2 ^ s)) = varpi L β j :=
    frobDiff_iterate_varpi_mul_two_pow hβ hs_le_L hjs_lt
  rw [pow_two_pow_sub_eq_frobDiff_iterate, ← frobDiffLinearMap_pow_apply, map_add, map_add,
    frobDiffLinearMap_pow_apply, frobDiffLinearMap_pow_apply, frobDiffLinearMap_pow_apply,
    frobDiff_iterate_two_pow, hi_zero, hj_eq, add_zero]

/-- Combined evaluation mechanism identity indexed directly by `i + j * 2 ^ s`. -/
theorem eval_mechanism_varpi_eq {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hm1 : 1 < m) (hmL : m ≤ 2 ^ L) (a : GF2Pow L) {i j : ℕ}
    (hi : i < 2 ^ (2 ^ (Nat.clog 2 m - 1)))
    (hj : j < 2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) :
    let l := Nat.clog 2 m
    let s := 2 ^ (l - 1)
    let b := a ^ 2 ^ s - a
    (a + varpi L β (i + j * 2 ^ s)) ^ 2 ^ s - (a + varpi L β (i + j * 2 ^ s)) =
      b + varpi L β j := by
  dsimp only
  rw [varpi_add_mul_two_pow β hi j, add_comm (varpi L β i), ← add_assoc]
  exact eval_mechanism_shift_eq hβ hm1 hmL a hi hj

/-! ### 3. Power Basis of the Top Cantor Basis Element $\beta_{2^L}$ -/

/-- The top basis vector $\beta_{\mathrm{top}} = \beta(2^L - 1)$ of a Cantor basis
(corresponding to $\beta_{2^L}$ in $1$-based indexing). -/
noncomputable def cantorTop {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) : GF2Pow L :=
  β ⟨2 ^ L - 1, Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos⟩

/-- Definitional unfolding of `cantorTop`. -/
theorem cantorTop_def {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) :
    cantorTop β = β ⟨2 ^ L - 1, Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos⟩ := rfl

private lemma pow_pow_mul_eq_self_local {M : Type*} [Monoid M] {x : M} {q d : ℕ}
    (hx : x ^ q ^ d = x) (k : ℕ) :
    x ^ q ^ (d * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

private lemma intermediateField_eq_top_of_finrank_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (E : IntermediateField K L)
    (h : Module.finrank K E = Module.finrank K L) : E = ⊤ :=
  IntermediateField.toSubalgebra_injective
    (Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq h))

/-- The top Cantor basis element $\beta_{\mathrm{top}}$ generates `GF2Pow L` as an intermediate
field over $\mathbb{F}_2$. -/
theorem IsCantorBasis.adjoin_cantorTop_eq_top {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) :
    IntermediateField.adjoin (ZMod 2) {cantorTop β} = ⊤ := by
  cases L with
  | zero =>
    have hbot : (⊥ : IntermediateField (ZMod 2) (GF2Pow 0)) = ⊤ := by
      refine intermediateField_eq_top_of_finrank_eq _ ?_
      rw [IntermediateField.finrank_bot, gf2Pow_finrank, pow_zero]
    exact eq_top_iff.mpr (hbot ▸ bot_le)
  | succ L' =>
    let E := IntermediateField.adjoin (ZMod 2) {cantorTop β}
    by_contra hne
    let d := Module.finrank (ZMod 2) E
    have hd_dvd : d ∣ 2 ^ (L' + 1) := by
      rw [← gf2Pow_finrank (L' + 1)]
      exact ⟨Module.finrank E (GF2Pow (L' + 1)),
        (Module.finrank_mul_finrank (ZMod 2) E (GF2Pow (L' + 1))).symm⟩
    have hd_ne : d ≠ 2 ^ (L' + 1) := by
      intro hdeq
      apply hne
      refine intermediateField_eq_top_of_finrank_eq _ ?_
      exact hdeq.trans (gf2Pow_finrank (L' + 1)).symm
    obtain ⟨k, _, hdk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd
    have hk_le' : k ≤ L' := by
      have hkle : k ≤ L' + 1 := by
        by_contra hgt
        have hlt : 2 ^ (L' + 1) < 2 ^ k := Nat.pow_lt_pow_right one_lt_two (not_le.mp hgt)
        have hle : d ≤ 2 ^ (L' + 1) := Nat.le_of_dvd (Nat.two_pow_pos (L' + 1)) hd_dvd
        omega
      have hk_ne : k ≠ L' + 1 := by
        intro hkl
        apply hd_ne
        rw [hdk, hkl]
      omega
    have hd_dvd_half : d ∣ 2 ^ L' := by
      rw [hdk]
      exact Nat.pow_dvd_pow 2 hk_le'
    have hmem : cantorTop β ∈ E := IntermediateField.mem_adjoin_simple_self (ZMod 2) (cantorTop β)
    have hfix_d : cantorTop β ^ 2 ^ d = cantorTop β := by
      have hiff := IntermediateField.mem_iff_pow_natCard_pow_finrank E (cantorTop β)
      rw [Nat.card_zmod] at hiff
      exact hiff.mp hmem
    obtain ⟨m, hm⟩ := hd_dvd_half
    have hfix_half : cantorTop β ^ 2 ^ (2 ^ L') = cantorTop β := by
      rw [hm]
      exact pow_pow_mul_eq_self_local hfix_d m
    have hzero : frobDiff^[2 ^ L'] (cantorTop β) = 0 := by
      rw [frobDiff_iterate_two_pow, hfix_half, sub_self]
    have hpos_half : 2 ^ L' ≤ 2 ^ (L' + 1) - 1 := by
      have hpow : 2 ^ (L' + 1) = 2 * 2 ^ L' := by ring
      have hpos : 1 ≤ 2 ^ L' := Nat.one_le_two_pow
      omega
    have hshift : frobDiff^[2 ^ L'] (cantorTop β) =
        β ⟨2 ^ (L' + 1) - 1 - 2 ^ L',
          Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.sub_lt (Nat.two_pow_pos (L' + 1)) Nat.one_pos)⟩ :=
      hβ.frobDiff_iterate ⟨2 ^ (L' + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (L' + 1)) Nat.one_pos⟩
        hpos_half
    rw [hshift] at hzero
    exact hβ.ne_zero _ hzero

/-- The top Cantor basis element $\beta_{\mathrm{top}}$ generates `GF2Pow L` as an
$\mathbb{F}_2$-subalgebra. -/
theorem IsCantorBasis.algebra_adjoin_cantorTop_eq_top {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) :
    Algebra.adjoin (ZMod 2) {cantorTop β} = ⊤ :=
  Algebra.adjoin_eq_top_of_primitive_element
    (Algebra.IsAlgebraic.isAlgebraic (cantorTop β)) hβ.adjoin_cantorTop_eq_top

/-- The minimal polynomial of $\beta_{\mathrm{top}}$ over $\mathbb{F}_2$ has degree $2^L$. -/
theorem IsCantorBasis.natDegree_minpoly_cantorTop {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) :
    (minpoly (ZMod 2) (cantorTop β)).natDegree = 2 ^ L := by
  have hint : IsIntegral (ZMod 2) (cantorTop β) := Algebra.IsIntegral.isIntegral _
  rw [← IntermediateField.adjoin.finrank hint, hβ.adjoin_cantorTop_eq_top,
    IntermediateField.finrank_top', gf2Pow_finrank]

/-- The minimal polynomial of $\beta_{\mathrm{top}}$ over $\mathbb{F}_2$ is monic. -/
theorem monic_minpoly_cantorTop {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) :
    (minpoly (ZMod 2) (cantorTop β)).Monic :=
  minpoly.monic (Algebra.IsIntegral.isIntegral _)

/-- The minimal polynomial of $\beta_{\mathrm{top}}$ over $\mathbb{F}_2$ is irreducible. -/
theorem irreducible_minpoly_cantorTop {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) :
    Irreducible (minpoly (ZMod 2) (cantorTop β)) :=
  minpoly.irreducible (Algebra.IsIntegral.isIntegral _)

/-- The `PowerBasis` of `GF2Pow L` over $\mathbb{F}_2$ generated by the top Cantor basis element
$\beta_{\mathrm{top}}$. -/
noncomputable def IsCantorBasis.cantorTopPowerBasis {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) : PowerBasis (ZMod 2) (GF2Pow L) :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (cantorTop β))
    hβ.adjoin_cantorTop_eq_top

/-- The generator of `IsCantorBasis.cantorTopPowerBasis` is `cantorTop β`. -/
@[simp]
theorem IsCantorBasis.cantorTopPowerBasis_gen {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) :
    hβ.cantorTopPowerBasis.gen = cantorTop β :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

/-- The dimension of `IsCantorBasis.cantorTopPowerBasis` is $2^L$. -/
@[simp]
theorem IsCantorBasis.cantorTopPowerBasis_dim {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) :
    hβ.cantorTopPowerBasis.dim = 2 ^ L := by
  rw [cantorTopPowerBasis, PowerBasis.ofAdjoinSimpleEqTop_dim, hβ.natDegree_minpoly_cantorTop]

/-- The explicit `Module.Basis (Fin (2 ^ L)) (ZMod 2) (GF2Pow L)` consisting of the powers
$1, \beta_{\mathrm{top}}, \dots, \beta_{\mathrm{top}}^{2^L - 1}$. -/
noncomputable def IsCantorBasis.powerBasis {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) : Module.Basis (Fin (2 ^ L)) (ZMod 2) (GF2Pow L) :=
  hβ.cantorTopPowerBasis.basis.reindex (finCongr hβ.cantorTopPowerBasis_dim)

/-- The $j$-th vector of `IsCantorBasis.powerBasis` is $\beta_{\mathrm{top}}^j$. -/
@[simp, grind =]
theorem IsCantorBasis.powerBasis_apply {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) (j : Fin (2 ^ L)) :
    hβ.powerBasis j = cantorTop β ^ (j : ℕ) := by
  rw [powerBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    hβ.cantorTopPowerBasis_gen]
  rfl

end Papers.arxiv_2505_03101
