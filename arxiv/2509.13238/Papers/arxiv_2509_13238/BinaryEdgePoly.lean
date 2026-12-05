module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.GraphLayout
public import Papers.arxiv_2509_13238.Tensoring

/-!
# Binary-Exponent Edge-Product Polynomials and Counterexample to `inapprox.tex:21`

This module formalizes:
1. A counterexample (`paperEdgePoly_K13_counterexample`) on the subcubic star `K_{1,3}` to the
   literal exponent formula `∏_{e ∈ E} (1 + x_i^{n_i(j)} x_j^{n_j(i)})` in `inapprox.tex:21`.
2. The binary-exponent repair `binaryEdgePoly` using `2 ^ neighborIdx G i j ∈ {1, 2, 4}`,
   achieving exact Nisan rank `2 ^ cutSize G S` (`nisanRank_binaryEdgePoly`) and exact tensored
   ROABP width `2 ^ (l * cutwidth G)` (`roWidth_tensor_binaryEdgePoly`).

## Main definitions

* `Papers.arxiv_2509_13238.edgeSet`, `neighborRank`, `neighborIdx`: ordered edges and neighbor
  ranks of a simple graph on `Fin n`.
* `Papers.arxiv_2509_13238.paperEdgePoly`, `binaryEdgePoly`: literal and repaired edge-product
  polynomials.

## Main results

* `Papers.arxiv_2509_13238.paperEdgePoly_K13_counterexample`: refutation on `K_{1,3}`.
* `Papers.arxiv_2509_13238.nisanRank_binaryEdgePoly`: exact rank `2 ^ cutSize G S`.
* `Papers.arxiv_2509_13238.roWidth_tensor_binaryEdgePoly`: `roWidth = 2 ^ (l * cutwidth G)`.
-/

public section

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset

/-! ### Edge-Product Polynomials: Counterexample to `inapprox.tex:21` and Binary-Exponent Repair -/

section EdgeProductPolynomials

variable (F : Type*) [Field F] {n : ℕ}

/-- Canonical undirected edge set `{(i, j) | i < j ∧ G.Adj i j}` of a simple graph on `Fin n`. -/
def edgeSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

theorem mem_edgeSet {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e : Fin n × Fin n} :
    e ∈ edgeSet G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  simp [edgeSet]

/-- 1-based neighbor rank `n_i(j)` (`inapprox.tex:19`): number of neighbors of `i` at most `j`. -/
def neighborRank (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun u => G.Adj i u ∧ u ≤ j).card

theorem neighborRank_pos {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {i j : Fin n} (hadj : G.Adj i j) : 1 ≤ neighborRank G i j :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj, le_rfl⟩⟩

theorem neighborRank_le_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    neighborRank G i j ≤ G.degree i := by
  unfold neighborRank
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu => ?_
  exact (SimpleGraph.mem_neighborFinset G i u).mpr (Finset.mem_filter.mp hu).2.1

/-- 0-based neighbor index: number of neighbors of `i` strictly less than `j`. -/
def neighborIdx (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun u => G.Adj i u ∧ u < j).card

theorem neighborIdx_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    neighborIdx G i j = (Finset.univ.filter fun u => G.Adj i u ∧ u < j).card := by
  rfl

theorem neighborRank_eq_neighborIdx_add_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hadj : G.Adj i j) :
    neighborRank G i j = neighborIdx G i j + 1 := by
  unfold neighborRank neighborIdx
  have heq : (Finset.univ.filter fun u => G.Adj i u ∧ u ≤ j) =
      insert j (Finset.univ.filter fun u => G.Adj i u ∧ u < j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨ha, hle⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨ha, hlt⟩
    · rintro (rfl | ⟨ha, hlt⟩)
      · exact ⟨hadj, le_rfl⟩
      · exact ⟨ha, le_of_lt hlt⟩
  rw [heq, Finset.card_insert_of_notMem (by simp)]

theorem neighborIdx_lt_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hadj : G.Adj i j) : neighborIdx G i j < G.degree i := by
  unfold neighborIdx
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
  · rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hu).2.1
  · have hj := hsub ((SimpleGraph.mem_neighborFinset G i j).mpr hadj)
    exact lt_irrefl j (Finset.mem_filter.mp hj).2.2

theorem neighborIdx_injOn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    Set.InjOn (neighborIdx G i) { j : Fin n | G.Adj i j } := by
  intro j₁ hj₁ j₂ hj₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_card : neighborIdx G i j₁ < neighborIdx G i j₂ := by
      unfold neighborIdx
      refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
      · have h := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, lt_trans h.2 hlt⟩
      · have hj := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁, hlt⟩)
        exact lt_irrefl j₁ (Finset.mem_filter.mp hj).2.2
    omega
  · have hlt_card : neighborIdx G i j₂ < neighborIdx G i j₁ := by
      unfold neighborIdx
      refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
      · have h := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, lt_trans h.2 hgt⟩
      · have hj := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂, hgt⟩)
        exact lt_irrefl j₂ (Finset.mem_filter.mp hj).2.2
    omega

/-- The literal edge-product polynomial written in `inapprox.tex:21`:
`∏_{i < j, {i,j} ∈ E} (1 + x_i^{n_i(j)} x_j^{n_j(i)})`. -/
noncomputable def paperEdgePoly (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    MvPolynomial (Fin n) F :=
  ∏ e ∈ edgeSet G,
    (1 + (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
      (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1)

/-- The subcubic star graph `K_{1,3}` on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
@[expose] def starK13 : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

instance instDecidableRelStarK13 : DecidableRel starK13.Adj := by
  intro a b; unfold starK13; dsimp only; infer_instance

theorem starK13_adj_iff (a b : Fin 4) :
    starK13.Adj a b ↔ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) :=
  Iff.rfl

/-- **Counterexample to the literal edge-product formula in `inapprox.tex:21`**:
on the subcubic star `K_{1,3}` (`∀ v, deg(v) ≤ 3`) and cut `S = {0}`, `cutSize starK13 {0} = 3`
so `2 ^ cutSize = 8`, yet `(paperEdgePoly F starK13).degreeOf 0 ≤ 6` (because the exponents
`1, 2, 3` satisfy `1 + 2 = 3`), forcing `nisanRank (paperEdgePoly F starK13) {0} ≤ 7 < 8` over
every field `F`. -/
theorem paperEdgePoly_K13_counterexample :
    (∀ v : Fin 4, starK13.degree v ≤ 3) ∧
      cutSize starK13 ({0} : Finset (Fin 4)) = 3 ∧
      nisanRank (paperEdgePoly F starK13) ({0} : Finset (Fin 4)) <
        2 ^ cutSize starK13 ({0} : Finset (Fin 4)) := by
  have hdeg3 : ∀ v : Fin 4, starK13.degree v ≤ 3 := by decide
  have hcut : cutSize starK13 ({0} : Finset (Fin 4)) = 3 := by decide
  refine ⟨hdeg3, hcut, ?_⟩
  rw [hcut]
  have hedge : edgeSet starK13 = {(0, 1), (0, 2), (0, 3)} := by decide
  have hr1 : neighborRank starK13 0 1 = 1 := by decide
  have hr2 : neighborRank starK13 0 2 = 2 := by decide
  have hr3 : neighborRank starK13 0 3 = 3 := by decide
  have hdeg0 : (paperEdgePoly F starK13).degreeOf 0 ≤ 6 := by
    unfold paperEdgePoly
    rw [hedge,
      Finset.prod_insert (by decide : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3)} : Finset _)),
      Finset.prod_insert (by decide : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3)} : Finset _)),
      Finset.prod_singleton, hr1, hr2, hr3]
    have hterm (k : ℕ) (j : Fin 4) (hj : j ≠ 0) (r : ℕ) :
        ((1 : MvPolynomial (Fin 4) F) + X 0 ^ k * X j ^ r).degreeOf 0 ≤ k := by
      refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
      · simp
      · refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
        have h1 : ((X 0 : MvPolynomial (Fin 4) F) ^ k).degreeOf 0 ≤ k := by
          simp
        have h2 : ((X j : MvPolynomial (Fin 4) F) ^ r).degreeOf 0 ≤ 0 := by
          refine (MvPolynomial.degreeOf_pow_le 0 (X j : MvPolynomial (Fin 4) F) r).trans ?_
          rw [MvPolynomial.degreeOf_X_of_ne hj.symm]; simp
        omega
    have h1 := hterm 1 1 (by decide) (neighborRank starK13 1 0)
    have h2 := hterm 2 2 (by decide) (neighborRank starK13 2 0)
    have h3 := hterm 3 3 (by decide) (neighborRank starK13 3 0)
    have hm1 := MvPolynomial.degreeOf_mul_le 0
      ((1 : MvPolynomial (Fin 4) F) + X 0 ^ 1 * X 1 ^ neighborRank starK13 1 0)
      (((1 : MvPolynomial (Fin 4) F) + X 0 ^ 2 * X 2 ^ neighborRank starK13 2 0) *
       ((1 : MvPolynomial (Fin 4) F) + X 0 ^ 3 * X 3 ^ neighborRank starK13 3 0))
    have hm2 := MvPolynomial.degreeOf_mul_le 0
      ((1 : MvPolynomial (Fin 4) F) + X 0 ^ 2 * X 2 ^ neighborRank starK13 2 0)
      ((1 : MvPolynomial (Fin 4) F) + X 0 ^ 3 * X 3 ^ neighborRank starK13 3 0)
    dsimp only
    omega
  -- Row space on `S = {0}` is spanned by the 7 rows `X_0^k` (`k ∈ Fin 7`).
  let rows : Fin 7 → ((Fin 4 →₀ ℕ) → F) :=
    fun k => nisanRow (paperEdgePoly F starK13) {0} (Finsupp.single 0 k.val)
  have hle : nisanRowSpace (paperEdgePoly F starK13) {0} ≤ Submodule.span F (Set.range rows) := by
    rw [nisanRowSpace_eq_span, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    by_cases hsupp : ∀ i : Fin 4, i ∉ ({0} : Finset (Fin 4)) → m i = 0
    · by_cases hm6 : m 0 < 7
      · have hmeq : m = Finsupp.single 0 (m 0) := by
          ext i
          by_cases hi : i = 0
          · subst hi; simp
          · simp [hi, hsupp i (by simp [hi])]
        rw [hmeq]
        exact Submodule.subset_span ⟨⟨m 0, hm6⟩, rfl⟩
      · have hzero : nisanRow (paperEdgePoly F starK13) {0} m = 0 := by
          funext u
          rw [Pi.zero_apply, nisanRow_apply]
          split_ifs with hs
          · by_contra hnz
            have hle0 := MvPolynomial.monomial_le_degreeOf 0 (mem_support_iff.mpr hnz)
            simp only [Finsupp.add_apply] at hle0
            omega
          · rfl
        rw [hzero]; exact Submodule.zero_mem _
    · have hzero : nisanRow (paperEdgePoly F starK13) {0} m = 0 := by
        funext u
        rw [Pi.zero_apply, nisanRow_apply]
        rw [ite_eq_right fun h => hsupp h.1]
      rw [hzero]; exact Submodule.zero_mem _
  classical
  let Srows : Finset ((Fin 4 →₀ ℕ) → F) := Finset.univ.image rows
  have hle' : nisanRowSpace (paperEdgePoly F starK13) {0} ≤
      Submodule.span F (Srows : Set ((Fin 4 →₀ ℕ) → F)) := by
    simpa [Srows, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hle
  have : FiniteDimensional F (Submodule.span F (Srows : Set ((Fin 4 →₀ ℕ) → F))) :=
    FiniteDimensional.span_of_finite F Srows.finite_toSet
  have hfin :
      Module.finrank F (Submodule.span F (Srows : Set ((Fin 4 →₀ ℕ) → F))) ≤ Srows.card := by
    simpa [Fintype.card_coe] using
      finrank_span_le_card (R := F) (s := (Srows : Set ((Fin 4 →₀ ℕ) → F)))
  have hcard : Srows.card ≤ 7 := Finset.card_image_le.trans (by simp)
  have hrk : nisanRank (paperEdgePoly F starK13) {0} ≤ 7 := by
    rw [nisanRank_eq_finrank]
    exact (Submodule.finrank_mono hle').trans (hfin.trans hcard)
  omega

/-- The binary-exponent repaired edge-product polynomial for Section 3:
`∏_{i < j, {i,j} ∈ E} (1 + x_i^{2^{neighborIdx G i j}} x_j^{2^{neighborIdx G j i}})`.
For graphs of maximum degree `≤ 3`, each exponent lies in `{1, 2, 4}`, eliminating subset-sum
collisions and giving exact Nisan rank `2 ^ cutSize G S` for every cut `S`. -/
noncomputable def binaryEdgePoly (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    MvPolynomial (Fin n) F :=
  ∏ e ∈ edgeSet G,
    (1 + (X e.1 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.1 e.2) *
      (X e.2 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.2 e.1))

theorem binaryEdgePoly_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    binaryEdgePoly F G =
      ∏ e ∈ edgeSet G,
        (1 + (X e.1 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.1 e.2) *
          (X e.2 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.2 e.1)) := by
  rfl

private theorem testBit_add_two_pow {a m : ℕ} (hm : m.testBit a = false) (b : ℕ) :
    (2 ^ a + m).testBit b = (decide (b = a) || m.testBit b) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq] at hm ⊢
  have hma : m / 2 ^ a % 2 = 0 := by
    have : m / 2 ^ a % 2 ≠ 1 := by simpa using hm
    omega
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · have h2 : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (2 ^ a + m) / 2 ^ b = 2 ^ (a - b) + m / 2 ^ b := by
      rw [h2, Nat.mul_add_div (Nat.two_pow_pos b)]
    have heven : 2 ∣ 2 ^ (a - b) := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := heven
    rw [hdiv, hk]
    simp [ne_of_lt hlt]
  · have hdiv : (2 ^ b + m) / 2 ^ b = 1 + m / 2 ^ b := by
      rw [show 2 ^ b + m = 2 ^ b * 1 + m by ring, Nat.mul_add_div (Nat.two_pow_pos b)]
    rw [hdiv]
    simp only [decide_true, Bool.true_or, decide_eq_true_eq]
    omega
  · -- `a < b`: show `2 ^ a + m % 2 ^ b < 2 ^ b` so quotient by `2 ^ b` is unchanged.
    have h2 : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    have hq_lt : (m % 2 ^ b) / 2 ^ a < 2 ^ (b - a) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), mul_comm, ← h2]
      exact Nat.mod_lt m (Nat.two_pow_pos b)
    have hq_even : (m % 2 ^ b) / 2 ^ a % 2 = 0 := by
      have hm_eq : m = m % 2 ^ b + 2 ^ b * (m / 2 ^ b) := (Nat.mod_add_div m (2 ^ b)).symm
      have hdiv_a : m / 2 ^ a = (m % 2 ^ b) / 2 ^ a + 2 ^ (b - a) * (m / 2 ^ b) := by
        have hrew : m = 2 ^ a * (2 ^ (b - a) * (m / 2 ^ b)) + m % 2 ^ b := by
          rw [← mul_assoc, ← h2, add_comm]; exact hm_eq
        conv_lhs => rw [hrew]
        rw [Nat.mul_add_div (Nat.two_pow_pos a), add_comm]
      have h2ba : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
      obtain ⟨k, hk⟩ := h2ba
      rw [hdiv_a, hk, mul_assoc] at hma
      omega
    have hq_le : (m % 2 ^ b) / 2 ^ a + 1 < 2 ^ (b - a) := by
      have h2ba : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
      omega
    have hrem_lt : 2 ^ a + m % 2 ^ b < 2 ^ b := by
      have hdm := Nat.div_add_mod (m % 2 ^ b) (2 ^ a)
      have hmod_lt := Nat.mod_lt (m % 2 ^ b) (Nat.two_pow_pos a)
      have hmul_le : 2 ^ a * ((m % 2 ^ b) / 2 ^ a + 1 + 1) ≤ 2 ^ a * 2 ^ (b - a) :=
        Nat.mul_le_mul_left _ hq_le
      rw [← h2] at hmul_le
      linarith
    have hdiv_b : (2 ^ a + m) / 2 ^ b = m / 2 ^ b := by
      have hm_eq : m = m % 2 ^ b + 2 ^ b * (m / 2 ^ b) := (Nat.mod_add_div m (2 ^ b)).symm
      conv_lhs => rw [hm_eq, ← add_assoc, add_comm (2 ^ a + m % 2 ^ b)]
      rw [Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hrem_lt, add_zero]
    rw [hdiv_b]
    simp [ne_of_gt hgt]

private theorem testBit_sum_two_pow (t : Finset ℕ) (b : ℕ) :
    (∑ k ∈ t, 2 ^ k).testBit b = decide (b ∈ t) := by
  classical
  induction t using Finset.induction_on generalizing b with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : (∑ k ∈ t, 2 ^ k).testBit a = false := by rw [ih a]; simp [ha]
    rw [testBit_add_two_pow hfa b, ih b]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]

private theorem testBit_sum_pow_two_inj {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : Set.InjOn f s) (b : ℕ) :
    (∑ x ∈ s, 2 ^ f x).testBit b = decide (∃ x ∈ s, f x = b) := by
  classical
  have himg : ∑ x ∈ s, 2 ^ f x = ∑ k ∈ s.image f, 2 ^ k := by
    rw [Finset.sum_image (fun x hx y hy h => hf hx hy h)]
  rw [himg, testBit_sum_two_pow]
  simp [Finset.mem_image]

/-- Individual degree bound: for graphs of max degree `≤ 3`, every variable has degree at most `7`
in `binaryEdgePoly F G`. -/
theorem degreeOf_binaryEdgePoly_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (v : Fin n) :
    (binaryEdgePoly F G).degreeOf v ≤ 7 := by
  unfold binaryEdgePoly
  have hprod :
      (∏ e ∈ edgeSet G,
        (1 + (X e.1 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.1 e.2) *
          (X e.2 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.2 e.1))).degreeOf v ≤
      ∑ e ∈ edgeSet G,
        (1 + (X e.1 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.1 e.2) *
          (X e.2 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.2 e.1)).degreeOf v := by
    classical
    induction (edgeSet G) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.degreeOf_mul_le v _ _).trans (Nat.add_le_add_left ih _)
  refine hprod.trans ?_
  let inc : Finset (Fin n × Fin n) := (edgeSet G).filter fun e => e.1 = v ∨ e.2 = v
  let other : Fin n × Fin n → Fin n := fun e => if e.1 = v then e.2 else e.1
  have hterm : ∀ e ∈ edgeSet G,
      (1 + (X e.1 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.1 e.2) *
        (X e.2 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.2 e.1)).degreeOf v ≤
      if e.1 = v ∨ e.2 = v then 2 ^ neighborIdx G v (other e) else 0 := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hne12 : e.1 ≠ e.2 := ne_of_lt he'.1
    refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
    have h1 := MvPolynomial.degreeOf_pow_le v (X e.1 : MvPolynomial (Fin n) F)
      (2 ^ neighborIdx G e.1 e.2)
    have h2 := MvPolynomial.degreeOf_pow_le v (X e.2 : MvPolynomial (Fin n) F)
      (2 ^ neighborIdx G e.2 e.1)
    by_cases hv1 : e.1 = v
    · subst hv1
      rw [MvPolynomial.degreeOf_X_of_ne hne12] at h2
      rw [MvPolynomial.degreeOf_X] at h1
      simp only [true_or, ↓reduceIte, other, mul_one, mul_zero] at h1 h2 ⊢
      omega
    · by_cases hv2 : e.2 = v
      · subst hv2
        rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hne12)] at h1
        rw [MvPolynomial.degreeOf_X] at h2
        simp only [hv1, false_or, ↓reduceIte, other, mul_one, mul_zero] at h1 h2 ⊢
        omega
      · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hv1)] at h1
        rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hv2)] at h2
        simp only [hv1, hv2, or_self, ↓reduceIte, mul_zero] at h1 h2 ⊢
        omega
  have hsum_le : (∑ e ∈ edgeSet G,
      (1 + (X e.1 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.1 e.2) *
        (X e.2 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.2 e.1)).degreeOf v) ≤
      ∑ e ∈ inc, 2 ^ neighborIdx G v (other e) := by
    calc _ ≤ ∑ e ∈ edgeSet G,
          if e.1 = v ∨ e.2 = v then 2 ^ neighborIdx G v (other e) else 0 :=
          Finset.sum_le_sum hterm
      _ = ∑ e ∈ inc, 2 ^ neighborIdx G v (other e) := by
          rw [Finset.sum_filter]
  refine hsum_le.trans ?_
  have hinj : Set.InjOn (fun e => neighborIdx G v (other e)) inc := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := Finset.mem_filter.mp he₁
    have h2 := Finset.mem_filter.mp he₂
    have he1' := (Finset.mem_filter.mp h1.1).2
    have he2' := (Finset.mem_filter.mp h2.1).2
    have hadj1 : G.Adj v (other e₁) := by
      dsimp only [other]
      rcases h1.2 with rfl | rfl
      · simp [he1'.2]
      · simp [ne_of_lt he1'.1, he1'.2.symm]
    have hadj2 : G.Adj v (other e₂) := by
      dsimp only [other]
      rcases h2.2 with rfl | rfl
      · simp [he2'.2]
      · simp [ne_of_lt he2'.1, he2'.2.symm]
    have hoth : other e₁ = other e₂ := neighborIdx_injOn G v hadj1 hadj2 heq
    dsimp only [other] at hoth
    rcases h1.2 with h1a | h1b <;> rcases h2.2 with h2a | h2b
    · simp only [h1a, h2a, ↓reduceIte] at hoth
      exact Prod.ext (h1a.trans h2a.symm) hoth
    · have h2ne : e₂.1 ≠ v := h2b ▸ ne_of_lt he2'.1
      simp only [h1a, h2ne, ↓reduceIte] at hoth
      have : e₂.1 < e₁.2 := lt_trans (h2b ▸ he2'.1) (h1a ▸ he1'.1)
      rw [hoth] at this; exact absurd this (lt_irrefl _)
    · have h1ne : e₁.1 ≠ v := h1b ▸ ne_of_lt he1'.1
      simp only [h2a, h1ne, ↓reduceIte] at hoth
      have : e₁.1 < e₂.2 := lt_trans (h1b ▸ he1'.1) (h2a ▸ he2'.1)
      rw [hoth] at this; exact absurd this (lt_irrefl _)
    · have h1ne : e₁.1 ≠ v := h1b ▸ ne_of_lt he1'.1
      have h2ne : e₂.1 ≠ v := h2b ▸ ne_of_lt he2'.1
      simp only [h1ne, h2ne, ↓reduceIte] at hoth
      exact Prod.ext hoth (h1b.trans h2b.symm)
  have hsub : inc.image (fun e => neighborIdx G v (other e)) ⊆ Finset.range 3 := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    have h1 := Finset.mem_filter.mp he
    have he1' := (Finset.mem_filter.mp h1.1).2
    have hadj : G.Adj v (other e) := by
      dsimp only [other]
      rcases h1.2 with rfl | rfl
      · simp [he1'.2]
      · simp [ne_of_lt he1'.1, he1'.2.symm]
    exact Finset.mem_range.mpr (lt_of_lt_of_le (neighborIdx_lt_degree G hadj) (hdeg v))
  have himg_sum : (∑ e ∈ inc, 2 ^ neighborIdx G v (other e)) =
      ∑ b ∈ inc.image (fun e => neighborIdx G v (other e)), 2 ^ b := by
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  rw [himg_sum]
  calc (∑ b ∈ inc.image (fun e => neighborIdx G v (other e)), 2 ^ b)
      ≤ ∑ b ∈ Finset.range 3, 2 ^ b := Finset.sum_le_sum_of_subset hsub
    _ = 7 := by decide

theorem totalDegree_binaryEdgePoly_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) :
    (binaryEdgePoly F G).totalDegree ≤ 7 * n := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hsum : m.sum (fun _ e => e) = ∑ i : Fin n, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
  rw [hsum]
  calc (∑ i : Fin n, m i)
      ≤ ∑ i : Fin n, 7 := Finset.sum_le_sum fun i _ =>
        (MvPolynomial.monomial_le_degreeOf i hm).trans (degreeOf_binaryEdgePoly_le F hdeg i)
    _ = 7 * n := by simp [mul_comm]

theorem binaryEdgePoly_coeff_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (binaryEdgePoly F G).coeff 0 = 1 := by
  have hev : MvPolynomial.eval (0 : Fin n → F) (binaryEdgePoly F G) = 1 := by
    unfold binaryEdgePoly
    rw [map_prod]
    refine Finset.prod_eq_one fun e _ => ?_
    simp
  rwa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hev

theorem binaryEdgePoly_ne_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    binaryEdgePoly F G ≠ 0 := by
  intro h0
  have := binaryEdgePoly_coeff_zero F G
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact zero_ne_one this

/-- **Exact Nisan rank of `binaryEdgePoly F G`**: for ANY simple graph `G` on `Fin n` and ANY
subset `S ⊆ Fin n`, `nisanRank (binaryEdgePoly F G) S = 2 ^ cutSize G S`. -/
theorem nisanRank_binaryEdgePoly (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    nisanRank (binaryEdgePoly F G) S = 2 ^ cutSize G S := by
  classical
  let E₁ : Finset (Fin n × Fin n) := (edgeSet G).filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  let E₂ : Finset (Fin n × Fin n) := (edgeSet G).filter fun e => e.1 ∉ S ∧ e.2 ∉ S
  let E₃ : Finset (Fin n × Fin n) :=
    (edgeSet G).filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)
  let edgeTerm (e : Fin n × Fin n) : MvPolynomial (Fin n) F :=
    (X e.1 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.1 e.2) *
      (X e.2 : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G e.2 e.1)
  have hpart : edgeSet G = E₁ ∪ (E₂ ∪ E₃) := by
    ext e
    simp only [E₁, E₂, E₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> tauto
  have hdisj12 : Disjoint E₁ E₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  have hdisj13 : Disjoint E₁ E₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by
    rcases h3 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h h1.2
    · exact h h1.1
  have hdisj23 : Disjoint E₂ E₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by
    rcases h3 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h2.1 h
    · exact h2.2 h
  let P₁ : MvPolynomial (Fin n) F := ∏ e ∈ E₁, (1 + edgeTerm e)
  let P₂ : MvPolynomial (Fin n) F := ∏ e ∈ E₂, (1 + edgeTerm e)
  let sEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.1 else e.2
  let cEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.2 else e.1
  let gL (T : Finset (Fin n × Fin n)) : MvPolynomial (Fin n) F :=
    P₁ * ∏ e ∈ T, (X (sEnd e) : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G (sEnd e) (cEnd e))
  let gR (T : Finset (Fin n × Fin n)) : MvPolynomial (Fin n) F :=
    P₂ * ∏ e ∈ T, (X (cEnd e) : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G (cEnd e) (sEnd e))
  have hbin_eq : binaryEdgePoly F G = ∑ T ∈ E₃.powerset, gL T * gR T := by
    unfold binaryEdgePoly
    rw [hpart, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
      Finset.prod_union hdisj23]
    have hexp : (∏ e ∈ E₃, (1 + edgeTerm e)) = ∑ T ∈ E₃.powerset, ∏ e ∈ T, edgeTerm e := by
      have h := Finset.prod_add edgeTerm
        (fun _ : Fin n × Fin n => (1 : MvPolynomial (Fin n) F)) E₃
      simpa [add_comm] using h
    rw [hexp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hsplit : (∏ e ∈ T, edgeTerm e) =
        (∏ e ∈ T, (X (sEnd e) : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G (sEnd e) (cEnd e))) *
        (∏ e ∈ T, (X (cEnd e) : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G (cEnd e) (sEnd e)))
          := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      dsimp only [edgeTerm, sEnd, cEnd]
      by_cases h1 : e.1 ∈ S
      · simp [h1]
      · simp [h1, mul_comm]
    rw [hsplit]
    dsimp only [gL, gR]
    ring
  -- Helper: monomials in `gL T` (resp. `gR T`) are supported on `S` (resp. `Sᶜ`) and encode `T`
  -- uniquely via `testBit`.
  have hgL_supp : ∀ T ∈ E₃.powerset, gL T ∈ supported F (S : Set (Fin n)) := by
    intro T hT
    refine Subalgebra.mul_mem _ ?_ ?_
    · refine Subalgebra.prod_mem _ fun e he => ?_
      have he' := (Finset.mem_filter.mp he).2
      refine Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ ?_ ?_)
      · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr he'.1) _
      · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr he'.2) _
    · refine Subalgebra.prod_mem _ fun e he => ?_
      have he3 := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT he)).2
      have hs : sEnd e ∈ S := by
        dsimp only [sEnd]; rcases he3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hs) _
  have hgR_supp : ∀ T ∈ E₃.powerset, gR T ∈ supported F ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro T hT
    refine Subalgebra.mul_mem _ ?_ ?_
    · refine Subalgebra.prod_mem _ fun e he => ?_
      have he' := (Finset.mem_filter.mp he).2
      refine Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ ?_ ?_)
      · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Finset.mem_compl.mpr he'.1)) _
      · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Finset.mem_compl.mpr he'.2)) _
    · refine Subalgebra.prod_mem _ fun e he => ?_
      have he3 := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT he)).2
      have hc : cEnd e ∈ Sᶜ := by
        dsimp only [cEnd]; rcases he3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hc) _
  -- Monomial support characterization of `gL T` and `gR T` via `testBit`.
  let rowSet (T : Finset (Fin n × Fin n)) : Set (Fin n →₀ ℕ) :=
    { m | ∀ e ∈ E₃, (m (sEnd e)).testBit (neighborIdx G (sEnd e) (cEnd e)) = decide (e ∈ T) }
  let colSet (T : Finset (Fin n × Fin n)) : Set (Fin n →₀ ℕ) :=
    { m | ∀ e ∈ E₃, (m (cEnd e)).testBit (neighborIdx G (cEnd e) (sEnd e)) = decide (e ∈ T) }
  have hP1_exp : P₁ = ∑ U ∈ E₁.powerset, ∏ e ∈ U, edgeTerm e := by
    simpa [add_comm] using Finset.prod_add edgeTerm
      (fun _ : Fin n × Fin n => (1 : MvPolynomial (Fin n) F)) E₁
  have hP2_exp : P₂ = ∑ U ∈ E₂.powerset, ∏ e ∈ U, edgeTerm e := by
    simpa [add_comm] using Finset.prod_add edgeTerm
      (fun _ : Fin n × Fin n => (1 : MvPolynomial (Fin n) F)) E₂
  -- Expand a single product of monomials into a single monomial.
  have hmon_L : ∀ (T : Finset (Fin n × Fin n)) (U : Finset (Fin n × Fin n)),
      (∏ e ∈ U, edgeTerm e) *
        (∏ e ∈ T, (X (sEnd e) : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G (sEnd e) (cEnd e))) =
      monomial
        ((∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
            Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) +
          ∑ e ∈ T, Finsupp.single (sEnd e) (2 ^ neighborIdx G (sEnd e) (cEnd e))) (1 : F) := by
    intro T U
    have h1 : ∀ (s : Finset (Fin n × Fin n)) (w : Fin n × Fin n → (Fin n →₀ ℕ)),
        (∏ e ∈ s, monomial (w e) (1 : F)) = monomial (∑ e ∈ s, w e) (1 : F) := by
      intro s w
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.monomial_mul_monomial, one_mul]
    have hU : (∏ e ∈ U, edgeTerm e) =
        monomial (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
          Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) (1 : F) := by
      rw [← h1 U]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [edgeTerm]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    have hT : (∏ e ∈ T, (X (sEnd e) : MvPolynomial (Fin n) F) ^
          (2 ^ neighborIdx G (sEnd e) (cEnd e))) =
        monomial (∑ e ∈ T,
          Finsupp.single (sEnd e) (2 ^ neighborIdx G (sEnd e) (cEnd e))) (1 : F) := by
      rw [← h1 T]
      refine Finset.prod_congr rfl fun e _ => MvPolynomial.X_pow_eq_monomial
    rw [hU, hT, MvPolynomial.monomial_mul_monomial, one_mul]
  have hmon_R : ∀ (T : Finset (Fin n × Fin n)) (U : Finset (Fin n × Fin n)),
      (∏ e ∈ U, edgeTerm e) *
        (∏ e ∈ T, (X (cEnd e) : MvPolynomial (Fin n) F) ^ (2 ^ neighborIdx G (cEnd e) (sEnd e))) =
      monomial
        ((∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
            Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) +
          ∑ e ∈ T, Finsupp.single (cEnd e) (2 ^ neighborIdx G (cEnd e) (sEnd e))) (1 : F) := by
    intro T U
    have h1 : ∀ (s : Finset (Fin n × Fin n)) (w : Fin n × Fin n → (Fin n →₀ ℕ)),
        (∏ e ∈ s, monomial (w e) (1 : F)) = monomial (∑ e ∈ s, w e) (1 : F) := by
      intro s w
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.monomial_mul_monomial, one_mul]
    have hU : (∏ e ∈ U, edgeTerm e) =
        monomial (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
          Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) (1 : F) := by
      rw [← h1 U]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [edgeTerm]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    have hT : (∏ e ∈ T, (X (cEnd e) : MvPolynomial (Fin n) F) ^
          (2 ^ neighborIdx G (cEnd e) (sEnd e))) =
        monomial (∑ e ∈ T,
          Finsupp.single (cEnd e) (2 ^ neighborIdx G (cEnd e) (sEnd e))) (1 : F) := by
      rw [← h1 T]
      refine Finset.prod_congr rfl fun e _ => MvPolynomial.X_pow_eq_monomial
    rw [hU, hT, MvPolynomial.monomial_mul_monomial, one_mul]
  -- Extract bits from any monomial in `gL T`:
  have hrow_L : ∀ T ∈ E₃.powerset, ∀ m ∈ (gL T).support, m ∈ rowSet T := by
    intro T hT m hm
    have hTsub : T ⊆ E₃ := Finset.mem_powerset.mp hT
    have hgL_sum : gL T = ∑ U ∈ E₁.powerset,
        monomial
          ((∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
              Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) +
            ∑ e ∈ T, Finsupp.single (sEnd e) (2 ^ neighborIdx G (sEnd e) (cEnd e))) (1 : F) := by
      dsimp only [gL]; rw [hP1_exp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun U _ => hmon_L T U
    rw [hgL_sum] at hm
    obtain ⟨U, hU, hmU⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hUsub : U ⊆ E₁ := Finset.mem_powerset.mp hU
    have hmeq : m = (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
          Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) +
        ∑ e ∈ T, Finsupp.single (sEnd e) (2 ^ neighborIdx G (sEnd e) (cEnd e)) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmU)
    intro e0 he0
    set u := sEnd e0
    set v := cEnd e0
    have he0_mem := (Finset.mem_filter.mp he0).1
    have he0_side := (Finset.mem_filter.mp he0).2
    have huS : u ∈ S := by
      dsimp only [u, sEnd]; rcases he0_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hvSc : v ∉ S := by
      dsimp only [v, cEnd]; rcases he0_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hadj_uv : G.Adj u v := by
      have hadj := (Finset.mem_filter.mp he0_mem).2.2
      dsimp only [u, v, sEnd, cEnd]
      by_cases h1 : e0.1 ∈ S
      · simp [h1, hadj]
      · simp [h1, hadj.symm]
    -- Collect all neighbors `w` of `u` contributing a `2 ^ neighborIdx G u w` term to `m u`.
    let W_U : Finset (Fin n) :=
      Finset.univ.filter fun w => (u, w) ∈ U ∨ (w, u) ∈ U
    let W_T : Finset (Fin n) :=
      Finset.univ.filter fun w => ∃ e ∈ T, sEnd e = u ∧ cEnd e = w
    have hdisjW : Disjoint W_U W_T := by
      rw [Finset.disjoint_left]
      intro w hwU hwT
      have hU' := (Finset.mem_filter.mp hwU).2
      have hT' := (Finset.mem_filter.mp hwT).2
      have hwS : w ∈ S := by
        rcases hU' with h | h
        · exact (Finset.mem_filter.mp (hUsub h)).2.2
        · exact (Finset.mem_filter.mp (hUsub h)).2.1
      obtain ⟨e, heT, _, rfl⟩ := hT'
      have he3 := (Finset.mem_filter.mp (hTsub heT)).2
      have hcSc : cEnd e ∉ S := by
        dsimp only [cEnd]; rcases he3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      exact hcSc hwS
    have hsumU_u : (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
        Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1) : Fin n →₀ ℕ)) u =
        ∑ w ∈ W_U, 2 ^ neighborIdx G u w := by
      rw [Finsupp.finsetSum_apply]
      have hsub_eq : (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
          Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1) : Fin n →₀ ℕ) u) =
          ∑ e ∈ U.filter (fun e => e.1 = u ∨ e.2 = u),
            2 ^ neighborIdx G u (if e.1 = u then e.2 else e.1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub he)).1).2.1
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases h1 : e.1 = u
        · have h2 : e.2 ≠ u := h1 ▸ ne_of_gt hlt
          simp [h1, h2]
        · by_cases h2 : e.2 = u
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hsub_eq]
      refine Finset.sum_bij (fun e _ => if e.1 = u then e.2 else e.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        have heU := (Finset.mem_filter.mp he).1
        have hor := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hor with h1 | h2
        · left
          simp only [h1, ↓reduceIte]
          have : (u, e.2) = e := Prod.ext h1.symm rfl
          rwa [this]
        · right
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub heU)).1).2.1
          have hne : e.1 ≠ u := h2 ▸ ne_of_lt hlt
          simp only [hne, ↓reduceIte]
          have : (e.1, u) = e := Prod.ext rfl h2.symm
          rwa [this]
      · intro e₁ he₁ e₂ he₂ heq
        have h1U := (Finset.mem_filter.mp he₁).1
        have h2U := (Finset.mem_filter.mp he₂).1
        have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h1U)).1).2.1
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h2U)).1).2.1
        rcases (Finset.mem_filter.mp he₁).2 with h1a | h1b <;>
          rcases (Finset.mem_filter.mp he₂).2 with h2a | h2b
        · simp only [h1a, h2a, ↓reduceIte] at heq; exact Prod.ext (h1a.trans h2a.symm) heq
        · have h2ne : e₂.1 ≠ u := h2b ▸ ne_of_lt hlt2
          simp only [h1a, h2ne, ↓reduceIte] at heq
          have : e₂.1 < e₁.2 := lt_trans (h2b ▸ hlt2) (h1a ▸ hlt1)
          rw [heq] at this; exact absurd this (lt_irrefl _)
        · have h1ne : e₁.1 ≠ u := h1b ▸ ne_of_lt hlt1
          simp only [h2a, h1ne, ↓reduceIte] at heq
          have : e₁.1 < e₂.2 := lt_trans (h1b ▸ hlt1) (h2a ▸ hlt2)
          rw [heq] at this; exact absurd this (lt_irrefl _)
        · have h1ne : e₁.1 ≠ u := h1b ▸ ne_of_lt hlt1
          have h2ne : e₂.1 ≠ u := h2b ▸ ne_of_lt hlt2
          simp only [h1ne, h2ne, ↓reduceIte] at heq
          exact Prod.ext heq (h1b.trans h2b.symm)
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with h | h
        · exact ⟨(u, w), Finset.mem_filter.mpr ⟨h, Or.inl rfl⟩, by simp⟩
        · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h)).1).2.1
          exact ⟨(w, u), Finset.mem_filter.mpr ⟨h, Or.inr rfl⟩, by simp [ne_of_lt hlt]⟩
    have hsumT_u : (∑ e ∈ T, Finsupp.single (sEnd e) (2 ^ neighborIdx G (sEnd e) (cEnd e))) u =
        ∑ w ∈ W_T, 2 ^ neighborIdx G u w := by
      rw [Finsupp.finsetSum_apply]
      have hsub_eq : (∑ e ∈ T, Finsupp.single (sEnd e) (2 ^ neighborIdx G (sEnd e) (cEnd e)) u) =
          ∑ e ∈ T.filter (fun e => sEnd e = u), 2 ^ neighborIdx G u (cEnd e) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : sEnd e = u
        · rw [h]; simp
        · simp [h]
      rw [hsub_eq]
      refine Finset.sum_bij (fun e _ => cEnd e) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).1,
          (Finset.mem_filter.mp he).2, rfl⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hs1 := (Finset.mem_filter.mp he₁).2
        have hs2 := (Finset.mem_filter.mp he₂).2
        have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub
          (Finset.mem_filter.mp he₁).1)).1).2.1
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub
          (Finset.mem_filter.mp he₂).1)).1).2.1
        dsimp only [sEnd, cEnd] at hs1 hs2 heq
        by_cases h1 : e₁.1 ∈ S <;> by_cases h2 : e₂.1 ∈ S
        · simp only [h1, h2, ↓reduceIte] at hs1 hs2 heq; exact Prod.ext (hs1.trans hs2.symm) heq
        · simp only [h1, h2, ↓reduceIte] at hs1 hs2 heq
          have : e₂.1 < e₁.2 := lt_trans (hs2 ▸ hlt2) (hs1 ▸ hlt1)
          rw [heq] at this; exact absurd this (lt_irrefl _)
        · simp only [h1, h2, ↓reduceIte] at hs1 hs2 heq
          have : e₁.1 < e₂.2 := lt_trans (hs1 ▸ hlt1) (hs2 ▸ hlt2)
          rw [← heq] at this; exact absurd this (lt_irrefl _)
        · simp only [h1, h2, ↓reduceIte] at hs1 hs2 heq; exact Prod.ext heq (hs1.trans hs2.symm)
      · intro w hw
        obtain ⟨e, heT, hsu, hcw⟩ := (Finset.mem_filter.mp hw).2
        exact ⟨e, Finset.mem_filter.mpr ⟨heT, hsu⟩, hcw⟩
    have hmu : m u = ∑ w ∈ W_U ∪ W_T, 2 ^ neighborIdx G u w := by
      rw [hmeq, Finsupp.add_apply, hsumU_u, hsumT_u, Finset.sum_union hdisjW]
    have hallAdj : ∀ w ∈ W_U ∪ W_T, G.Adj u w := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwU | hwT
      · rcases (Finset.mem_filter.mp hwU).2 with h | h
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h)).1).2.2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h)).1).2.2.symm
      · obtain ⟨e, heT, hsu, hcw⟩ := (Finset.mem_filter.mp hwT).2
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub heT)).1).2.2
        dsimp only [sEnd, cEnd] at hsu hcw
        by_cases h1 : e.1 ∈ S
        · simp only [h1, ↓reduceIte] at hsu hcw; rw [← hsu, ← hcw]; exact hadj
        · simp only [h1, ↓reduceIte] at hsu hcw; rw [← hsu, ← hcw]; exact hadj.symm
    have hinjW : Set.InjOn (neighborIdx G u) (W_U ∪ W_T : Finset (Fin n)) :=
      fun w₁ hw₁ w₂ hw₂ heq => neighborIdx_injOn G u (hallAdj w₁ hw₁) (hallAdj w₂ hw₂) heq
    rw [hmu, testBit_sum_pow_two_inj _ _ hinjW]
    have hiff : (∃ w ∈ W_U ∪ W_T, neighborIdx G u w = neighborIdx G u v) ↔ e0 ∈ T := by
      constructor
      · rintro ⟨w, hw, hidx⟩
        have hwv : w = v := neighborIdx_injOn G u (hallAdj w hw) hadj_uv hidx
        subst hwv
        rcases Finset.mem_union.mp hw with hwU | hwT
        · exfalso
          rcases (Finset.mem_filter.mp hwU).2 with h | h
          · exact hvSc (Finset.mem_filter.mp (hUsub h)).2.2
          · exact hvSc (Finset.mem_filter.mp (hUsub h)).2.1
        · obtain ⟨e, heT, hsu, hcv⟩ := (Finset.mem_filter.mp hwT).2
          have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub heT)).1).2.1
          have hlt0 := (Finset.mem_filter.mp he0_mem).2.1
          have heeq : e = e0 := by
            dsimp only [u, v, sEnd, cEnd] at hsu hcv
            by_cases h1 : e.1 ∈ S <;> by_cases h0 : e0.1 ∈ S
            · simp only [h1, h0, ↓reduceIte] at hsu hcv; exact Prod.ext hsu hcv
            · simp only [h1, h0, ↓reduceIte] at hsu hcv
              have : e.2 < e.1 := by rw [hcv, hsu]; exact hlt0
              exact absurd (lt_trans hlt1 this) (lt_irrefl _)
            · simp only [h1, h0, ↓reduceIte] at hsu hcv
              have : e.2 < e.1 := by rw [hsu, hcv]; exact hlt0
              exact absurd (lt_trans hlt1 this) (lt_irrefl _)
            · simp only [h1, h0, ↓reduceIte] at hsu hcv; exact Prod.ext hcv hsu
          rwa [← heeq]
      · intro he0T
        exact ⟨v, Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, e0, he0T, rfl, rfl⟩), rfl⟩
    simp only [hiff]
  have hcol_R : ∀ T ∈ E₃.powerset, ∀ m ∈ (gR T).support, m ∈ colSet T := by
    intro T hT m hm
    have hTsub : T ⊆ E₃ := Finset.mem_powerset.mp hT
    have hgR_sum : gR T = ∑ U ∈ E₂.powerset,
        monomial
          ((∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
              Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) +
            ∑ e ∈ T, Finsupp.single (cEnd e) (2 ^ neighborIdx G (cEnd e) (sEnd e))) (1 : F) := by
      dsimp only [gR]; rw [hP2_exp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun U _ => hmon_R T U
    rw [hgR_sum] at hm
    obtain ⟨U, hU, hmU⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hUsub : U ⊆ E₂ := Finset.mem_powerset.mp hU
    have hmeq : m = (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
          Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1))) +
        ∑ e ∈ T, Finsupp.single (cEnd e) (2 ^ neighborIdx G (cEnd e) (sEnd e)) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmU)
    intro e0 he0
    set u := cEnd e0
    set v := sEnd e0
    have he0_mem := (Finset.mem_filter.mp he0).1
    have he0_side := (Finset.mem_filter.mp he0).2
    have huSc : u ∉ S := by
      dsimp only [u, cEnd]; rcases he0_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hvS : v ∈ S := by
      dsimp only [v, sEnd]; rcases he0_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hadj_uv : G.Adj u v := by
      have hadj := (Finset.mem_filter.mp he0_mem).2.2
      dsimp only [u, v, sEnd, cEnd]
      by_cases h1 : e0.1 ∈ S
      · simp [h1, hadj.symm]
      · simp [h1, hadj]
    let W_U : Finset (Fin n) :=
      Finset.univ.filter fun w => (u, w) ∈ U ∨ (w, u) ∈ U
    let W_T : Finset (Fin n) :=
      Finset.univ.filter fun w => ∃ e ∈ T, cEnd e = u ∧ sEnd e = w
    have hdisjW : Disjoint W_U W_T := by
      rw [Finset.disjoint_left]
      intro w hwU hwT
      have hU' := (Finset.mem_filter.mp hwU).2
      have hT' := (Finset.mem_filter.mp hwT).2
      have hwSc : w ∉ S := by
        rcases hU' with h | h
        · exact (Finset.mem_filter.mp (hUsub h)).2.2
        · exact (Finset.mem_filter.mp (hUsub h)).2.1
      obtain ⟨e, heT, _, rfl⟩ := hT'
      have he3 := (Finset.mem_filter.mp (hTsub heT)).2
      have hsS : sEnd e ∈ S := by
        dsimp only [sEnd]; rcases he3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      exact hwSc hsS
    have hsumU_u : (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
        Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1) : Fin n →₀ ℕ)) u =
        ∑ w ∈ W_U, 2 ^ neighborIdx G u w := by
      rw [Finsupp.finsetSum_apply]
      have hsub_eq : (∑ e ∈ U, (Finsupp.single e.1 (2 ^ neighborIdx G e.1 e.2) +
          Finsupp.single e.2 (2 ^ neighborIdx G e.2 e.1) : Fin n →₀ ℕ) u) =
          ∑ e ∈ U.filter (fun e => e.1 = u ∨ e.2 = u),
            2 ^ neighborIdx G u (if e.1 = u then e.2 else e.1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub he)).1).2.1
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases h1 : e.1 = u
        · have h2 : e.2 ≠ u := h1 ▸ ne_of_gt hlt
          simp [h1, h2]
        · by_cases h2 : e.2 = u
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hsub_eq]
      refine Finset.sum_bij (fun e _ => if e.1 = u then e.2 else e.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        have heU := (Finset.mem_filter.mp he).1
        have hor := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hor with h1 | h2
        · left
          simp only [h1, ↓reduceIte]
          have : (u, e.2) = e := Prod.ext h1.symm rfl
          rwa [this]
        · right
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub heU)).1).2.1
          have hne : e.1 ≠ u := h2 ▸ ne_of_lt hlt
          simp only [hne, ↓reduceIte]
          have : (e.1, u) = e := Prod.ext rfl h2.symm
          rwa [this]
      · intro e₁ he₁ e₂ he₂ heq
        have h1U := (Finset.mem_filter.mp he₁).1
        have h2U := (Finset.mem_filter.mp he₂).1
        have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h1U)).1).2.1
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h2U)).1).2.1
        rcases (Finset.mem_filter.mp he₁).2 with h1a | h1b <;>
          rcases (Finset.mem_filter.mp he₂).2 with h2a | h2b
        · simp only [h1a, h2a, ↓reduceIte] at heq; exact Prod.ext (h1a.trans h2a.symm) heq
        · have h2ne : e₂.1 ≠ u := h2b ▸ ne_of_lt hlt2
          simp only [h1a, h2ne, ↓reduceIte] at heq
          have : e₂.1 < e₁.2 := lt_trans (h2b ▸ hlt2) (h1a ▸ hlt1)
          rw [heq] at this; exact absurd this (lt_irrefl _)
        · have h1ne : e₁.1 ≠ u := h1b ▸ ne_of_lt hlt1
          simp only [h2a, h1ne, ↓reduceIte] at heq
          have : e₁.1 < e₂.2 := lt_trans (h1b ▸ hlt1) (h2a ▸ hlt2)
          rw [heq] at this; exact absurd this (lt_irrefl _)
        · have h1ne : e₁.1 ≠ u := h1b ▸ ne_of_lt hlt1
          have h2ne : e₂.1 ≠ u := h2b ▸ ne_of_lt hlt2
          simp only [h1ne, h2ne, ↓reduceIte] at heq
          exact Prod.ext heq (h1b.trans h2b.symm)
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with h | h
        · exact ⟨(u, w), Finset.mem_filter.mpr ⟨h, Or.inl rfl⟩, by simp⟩
        · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h)).1).2.1
          exact ⟨(w, u), Finset.mem_filter.mpr ⟨h, Or.inr rfl⟩, by simp [ne_of_lt hlt]⟩
    have hsumT_u : (∑ e ∈ T, Finsupp.single (cEnd e) (2 ^ neighborIdx G (cEnd e) (sEnd e))) u =
        ∑ w ∈ W_T, 2 ^ neighborIdx G u w := by
      rw [Finsupp.finsetSum_apply]
      have hsub_eq : (∑ e ∈ T, Finsupp.single (cEnd e) (2 ^ neighborIdx G (cEnd e) (sEnd e)) u) =
          ∑ e ∈ T.filter (fun e => cEnd e = u), 2 ^ neighborIdx G u (sEnd e) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : cEnd e = u
        · rw [h]; simp
        · simp [h]
      rw [hsub_eq]
      refine Finset.sum_bij (fun e _ => sEnd e) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).1,
          (Finset.mem_filter.mp he).2, rfl⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hc1 := (Finset.mem_filter.mp he₁).2
        have hc2 := (Finset.mem_filter.mp he₂).2
        have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub
          (Finset.mem_filter.mp he₁).1)).1).2.1
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub
          (Finset.mem_filter.mp he₂).1)).1).2.1
        dsimp only [sEnd, cEnd] at hc1 hc2 heq
        by_cases h1 : e₁.1 ∈ S <;> by_cases h2 : e₂.1 ∈ S
        · simp only [h1, h2, ↓reduceIte] at hc1 hc2 heq; exact Prod.ext heq (hc1.trans hc2.symm)
        · simp only [h1, h2, ↓reduceIte] at hc1 hc2 heq
          have : e₁.2 < e₁.1 := by rw [hc1, ← hc2, heq]; exact hlt2
          exact absurd (lt_trans hlt1 this) (lt_irrefl _)
        · simp only [h1, h2, ↓reduceIte] at hc1 hc2 heq
          have : e₁.2 < e₁.1 := by rw [heq, hc1, ← hc2]; exact hlt2
          exact absurd (lt_trans hlt1 this) (lt_irrefl _)
        · simp only [h1, h2, ↓reduceIte] at hc1 hc2 heq; exact Prod.ext (hc1.trans hc2.symm) heq
      · intro w hw
        obtain ⟨e, heT, hcu, hsw⟩ := (Finset.mem_filter.mp hw).2
        exact ⟨e, Finset.mem_filter.mpr ⟨heT, hcu⟩, hsw⟩
    have hmu : m u = ∑ w ∈ W_U ∪ W_T, 2 ^ neighborIdx G u w := by
      rw [hmeq, Finsupp.add_apply, hsumU_u, hsumT_u, Finset.sum_union hdisjW]
    have hallAdj : ∀ w ∈ W_U ∪ W_T, G.Adj u w := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwU | hwT
      · rcases (Finset.mem_filter.mp hwU).2 with h | h
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h)).1).2.2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub h)).1).2.2.symm
      · obtain ⟨e, heT, hcu, hsw⟩ := (Finset.mem_filter.mp hwT).2
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub heT)).1).2.2
        dsimp only [sEnd, cEnd] at hcu hsw
        by_cases h1 : e.1 ∈ S
        · simp only [h1, ↓reduceIte] at hcu hsw; rw [← hcu, ← hsw]; exact hadj.symm
        · simp only [h1, ↓reduceIte] at hcu hsw; rw [← hcu, ← hsw]; exact hadj
    have hinjW : Set.InjOn (neighborIdx G u) (W_U ∪ W_T : Finset (Fin n)) :=
      fun w₁ hw₁ w₂ hw₂ heq => neighborIdx_injOn G u (hallAdj w₁ hw₁) (hallAdj w₂ hw₂) heq
    rw [hmu, testBit_sum_pow_two_inj _ _ hinjW]
    have hiff : (∃ w ∈ W_U ∪ W_T, neighborIdx G u w = neighborIdx G u v) ↔ e0 ∈ T := by
      constructor
      · rintro ⟨w, hw, hidx⟩
        have hwv : w = v := neighborIdx_injOn G u (hallAdj w hw) hadj_uv hidx
        subst hwv
        rcases Finset.mem_union.mp hw with hwU | hwT
        · exfalso
          rcases (Finset.mem_filter.mp hwU).2 with h | h
          · exact (Finset.mem_filter.mp (hUsub h)).2.2 hvS
          · exact (Finset.mem_filter.mp (hUsub h)).2.1 hvS
        · obtain ⟨e, heT, hcu, hsv⟩ := (Finset.mem_filter.mp hwT).2
          have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub heT)).1).2.1
          have hlt0 := (Finset.mem_filter.mp he0_mem).2.1
          have heeq : e = e0 := by
            dsimp only [u, v, sEnd, cEnd] at hcu hsv
            by_cases h1 : e.1 ∈ S <;> by_cases h0 : e0.1 ∈ S
            · simp only [h1, h0, ↓reduceIte] at hcu hsv; exact Prod.ext hsv hcu
            · simp only [h1, h0, ↓reduceIte] at hcu hsv
              have : e.2 < e.1 := by rw [hcu, hsv]; exact hlt0
              exact absurd (lt_trans hlt1 this) (lt_irrefl _)
            · simp only [h1, h0, ↓reduceIte] at hcu hsv
              have : e.2 < e.1 := by rw [hsv, hcu]; exact hlt0
              exact absurd (lt_trans hlt1 this) (lt_irrefl _)
            · simp only [h1, h0, ↓reduceIte] at hcu hsv; exact Prod.ext hcu hsv
          rwa [← heeq]
      · intro he0T
        exact ⟨v, Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, e0, he0T, rfl, rfl⟩), rfl⟩
    simp only [hiff]
  -- Apply `nisanRank_sum_eq_of_disjoint_blocks` on `E₃.powerset`.
  rw [hbin_eq]
  have hblocks := nisanRank_sum_eq_of_disjoint_blocks E₃.powerset (fun T => gL T * gR T) S
    rowSet colSet
    (fun T hT m hm => by
      have hnz := mem_support_iff.mp hm
      have hcoef := coeff_mul_of_mem_supported_compl (hgL_supp T hT) (hgR_supp T hT)
        (fun i hi => splitLeft_eq_zero_of_notMem S m hi)
        (fun i hi => splitRight_eq_zero_of_mem S m hi)
      rw [splitLeft_add_splitRight] at hcoef
      rw [hcoef] at hnz
      exact hrow_L T hT (splitLeft S m) (mem_support_iff.mpr (left_ne_zero_of_mul hnz)))
    (fun T hT m hm => by
      have hnz := mem_support_iff.mp hm
      have hcoef := coeff_mul_of_mem_supported_compl (hgL_supp T hT) (hgR_supp T hT)
        (fun i hi => splitLeft_eq_zero_of_notMem S m hi)
        (fun i hi => splitRight_eq_zero_of_mem S m hi)
      rw [splitLeft_add_splitRight] at hcoef
      rw [hcoef] at hnz
      exact hcol_R T hT (splitRight S m) (mem_support_iff.mpr (right_ne_zero_of_mul hnz)))
    (fun T₁ hT₁ T₂ hT₂ hne => Set.disjoint_left.mpr fun m h1 h2 => by
      apply hne
      ext e
      by_cases he : e ∈ E₃
      · have hb1 := h1 e he
        have hb2 := h2 e he
        have heq := hb1.symm.trans hb2
        simpa using heq
      · exact ⟨fun h => absurd (Finset.mem_powerset.mp hT₁ h) he,
          fun h => absurd (Finset.mem_powerset.mp hT₂ h) he⟩)
    (fun T₁ hT₁ T₂ hT₂ hne => Set.disjoint_left.mpr fun m h1 h2 => by
      apply hne
      ext e
      by_cases he : e ∈ E₃
      · have hb1 := h1 e he
        have hb2 := h2 e he
        have heq := hb1.symm.trans hb2
        simpa using heq
      · exact ⟨fun h => absurd (Finset.mem_powerset.mp hT₁ h) he,
          fun h => absurd (Finset.mem_powerset.mp hT₂ h) he⟩)
  rw [hblocks]
  have heach : ∀ T ∈ E₃.powerset, nisanRank (gL T * gR T) S = 1 := by
    intro T hT
    refine le_antisymm (nisanRank_mul_disjoint_le_one (hgL_supp T hT) (hgR_supp T hT))
      (one_le_nisanRank_of_ne_zero (mul_ne_zero ?_ ?_) S)
    · have hP1_ne : P₁ ≠ 0 := by
        intro h0
        have hev : MvPolynomial.eval (0 : Fin n → F) P₁ = 1 := by
          dsimp only [P₁]; rw [map_prod]
          refine Finset.prod_eq_one fun e _ => ?_; simp [edgeTerm]
        rw [h0, map_zero] at hev; exact zero_ne_one hev
      exact mul_ne_zero hP1_ne (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (X_ne_zero _))
    · have hP2_ne : P₂ ≠ 0 := by
        intro h0
        have hev : MvPolynomial.eval (0 : Fin n → F) P₂ = 1 := by
          dsimp only [P₂]; rw [map_prod]
          refine Finset.prod_eq_one fun e _ => ?_; simp [edgeTerm]
        rw [h0, map_zero] at hev; exact zero_ne_one hev
      exact mul_ne_zero hP2_ne (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (X_ne_zero _))
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset]
  congr 1
  -- Bijection between `E₃` and `G.interedges S Sᶜ`.
  rw [cutSize_eq_card_interedges]
  refine Finset.card_bij (fun e _ => (sEnd e, cEnd e)) ?_ ?_ ?_
  · intro e he
    have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have he2 := (Finset.mem_filter.mp he).2
    rw [SimpleGraph.mem_interedges_iff]
    dsimp only [sEnd, cEnd]
    rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, he1.2]
    · simp [h1, h2, he1.2.symm]
  · intro e₁ he₁ e₂ he₂ heq
    have hs := congrArg Prod.fst heq
    have hc := congrArg Prod.snd heq
    have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1
    have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1
    dsimp only [sEnd, cEnd] at hs hc
    by_cases h1 : e₁.1 ∈ S <;> by_cases h2 : e₂.1 ∈ S
    · simp only [h1, h2, ↓reduceIte] at hs hc; exact Prod.ext hs hc
    · simp only [h1, h2, ↓reduceIte] at hs hc
      have : e₁.2 < e₁.1 := by rw [hc, hs]; exact hlt2
      exact absurd (lt_trans hlt1 this) (lt_irrefl _)
    · simp only [h1, h2, ↓reduceIte] at hs hc
      have : e₁.2 < e₁.1 := by rw [hs, hc]; exact hlt2
      exact absurd (lt_trans hlt1 this) (lt_irrefl _)
    · simp only [h1, h2, ↓reduceIte] at hs hc; exact Prod.ext hc hs
  · rintro ⟨u, v⟩ huv
    rw [SimpleGraph.mem_interedges_iff] at huv
    rcases lt_or_gt_of_ne huv.2.2.ne with hlt | hgt
    · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
      huv.2.2⟩,
        Or.inl ⟨huv.1, Finset.mem_compl.mp huv.2.1⟩⟩, ?_⟩
      simp [sEnd, cEnd, huv.1]
    · refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hgt, huv.2.2.symm⟩,
        Or.inr ⟨Finset.mem_compl.mp huv.2.1, huv.1⟩⟩, ?_⟩
      simp [sEnd, cEnd, Finset.mem_compl.mp huv.2.1]

/-- Exact ROABP width of `tensorPoly 7 l (binaryEdgePoly F G)` for subcubic graphs (`n > 0`):
`roWidth (tensorPoly 7 l (binaryEdgePoly F G)) = 2 ^ (l * cutwidth G)`. -/
theorem roWidth_tensor_binaryEdgePoly {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 0 < n) (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (l : ℕ) :
    roWidth (tensorPoly 7 l (binaryEdgePoly F G)) = 2 ^ (l * cutwidth G) := by
  have hne : tensorPoly 7 l (binaryEdgePoly F G) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin n → F)) h0
    rw [map_zero, eval_zero_tensorPoly, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      binaryEdgePoly_coeff_zero, one_pow] at hev
    exact one_ne_zero hev
  have hrank : ∀ S : Finset (Fin n),
      nisanRank (tensorPoly 7 l (binaryEdgePoly F G)) S = 2 ^ (l * cutSize G S) := by
    intro S
    rw [nisanRank_tensorPoly (degreeOf_binaryEdgePoly_le F hdeg) l S,
      nisanRank_binaryEdgePoly F G S, ← pow_mul, mul_comm]
  apply le_antisymm
  · rw [roWidth_le_iff hn hne]
    obtain ⟨π, hπ⟩ := (cutwidth_le_iff G).mp le_rfl
    let σ : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n).symm).trans π
    refine ⟨σ, fun k => ?_⟩
    rw [hrank]
    have hpref : prefixSet σ k.val = layoutPrefix π k.val := by
      ext x; simp [mem_prefixSet, mem_layoutPrefix, σ]
    rw [hpref]
    have hcs : cutSize G (layoutPrefix π k.val) ≤ cutwidth G := by
      have hk : k.val ≤ Fintype.card (Fin n) := by
        rw [Fintype.card_fin]; exact Nat.le_of_lt_succ k.isLt
      exact (cutSize_layoutPrefix_le_cutwidthOfOrder G π hk).trans hπ
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left l hcs)
  · obtain ⟨σ, hσ⟩ := (roWidth_le_iff hn hne).mp le_rfl
    let π : Fin (Fintype.card (Fin n)) ≃ Fin n := (finCongr (Fintype.card_fin n)).trans σ
    have hcw : cutwidth G ≤ cutwidthOfOrder G π :=
      (cutwidth_le_iff G).mpr ⟨π, le_rfl⟩
    by_cases hl : l = 0
    · subst hl
      simp only [zero_mul, pow_zero]
      have h0 := hσ 0
      rw [hrank, Fin.val_zero, prefixSet_zero, cutSize_empty, mul_zero, pow_zero] at h0
      exact h0
    · have hle_all : ∀ k : ℕ, k ≤ Fintype.card (Fin n) →
          2 ^ (l * cutSize G (layoutPrefix π k)) ≤
            roWidth (tensorPoly 7 l (binaryEdgePoly F G)) := by
        intro k hk
        have hkn : k < n + 1 := by rw [Fintype.card_fin] at hk; omega
        have hpref : layoutPrefix π k = prefixSet σ k := by
          ext x; simp [mem_prefixSet, mem_layoutPrefix, π]
        rw [hpref, ← hrank]
        exact hσ ⟨k, hkn⟩
      obtain ⟨k, hk_eq⟩ : ∃ k : Fin (Fintype.card (Fin n) + 1),
          cutSize G (layoutPrefix π k.val) = cutwidthOfOrder G π := by
        have hne_u : (Finset.univ : Finset (Fin (Fintype.card (Fin n) + 1))).Nonempty :=
          ⟨0, Finset.mem_univ 0⟩
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup _ hne_u
          (fun j : Fin (Fintype.card (Fin n) + 1) => cutSize G (layoutPrefix π j.val))
        exact ⟨k, hk.symm⟩
      calc 2 ^ (l * cutwidth G)
          ≤ 2 ^ (l * cutwidthOfOrder G π) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left l hcw)
        _ = 2 ^ (l * cutSize G (layoutPrefix π k.val)) := by rw [hk_eq]
        _ ≤ roWidth (tensorPoly 7 l (binaryEdgePoly F G)) :=
            hle_all k.val (Nat.le_of_lt_succ k.isLt)

end EdgeProductPolynomials

end Papers.arxiv_2509_13238
