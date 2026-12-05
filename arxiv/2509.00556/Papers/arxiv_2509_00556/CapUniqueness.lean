module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kariane Calta, Sarah Covey, Timothy E.
   Goldberg, Lauren L. Rose, Daniel Rose-Levine, "Affine Equivalence of Subsets of
   $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets", arXiv:2509.00556 (v1),
   https://arxiv.org/abs/2509.00556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00556.ZeroSumSubspace

import Mathlib.FieldTheory.Finiteness

/-!
# Unconditional Affine Uniqueness of 7-Dimensional 11-Caps and 12-Caps in $\mathbb{F}_2^n$

This module establishes unconditional classification and affine uniqueness theorems for all quad
caps of affine dimension $7$ and cardinality $11$ or $12$ in $\mathbb{F}_2^n$, proved under
standard Lean axioms via $\mathbb{F}_2$-hyperplane double-counting and Hadamard inversion on the
Venn region cardinalities of $E(S)$:

1. **$\mathbb{F}_2$-hyperplane fiber counts and Hadamard inversion**:
   exact counts $2^{r-1}$ and $2^{r-2}$ for single and pair dot-product fibers on
   $\mathbb{F}_2^r$, together with first-moment and Hadamard inversion identities for arbitrary
   nonnegative integer weights on $\mathbb{F}_2^r$.
2. **11-caps of dimension 7**:
   for every quad cap $S \subseteq \mathbb{F}_2^n$ with $|S| = 11$ and $\dim(S) = 7$, we have
   $\dim_{\mathbb{F}_2} E(S) = 3$, the isolated-point region is empty, and for any ordered basis of
   $E(S)$ there exists a nonzero functional $c_0 \in \mathbb{F}_2^3$ such that
   $|v(u)| = 2$ when $u \cdot c_0 = 1$ and $|v(u)| = 1$ when $u \neq 0$ and $u \cdot c_0 = 0$.
   Transitivity of $\mathrm{GL}_3(\mathbb{F}_2)$ on nonzero functionals implies that any two
   $7$-dimensional $11$-caps in $\mathbb{F}_2^n$ are affinely equivalent.
3. **12-caps of dimension 7**:
   for every quad cap $S \subseteq \mathbb{F}_2^n$ with $|S| = 12$ and $\dim(S) = 7$, we have
   $\dim_{\mathbb{F}_2} E(S) = 4$, and for any ordered basis of $E(S)$ there exists a
   $2$-dimensional subspace $U \le \mathbb{F}_2^4$ such that $|v(u)| = 0$ for $u \in U$ and
   $|v(u)| = 1$ for $u \notin U$. Transitivity of $\mathrm{GL}_4(\mathbb{F}_2)$ on $2$-dimensional
   subspaces implies that any two $7$-dimensional $12$-caps in $\mathbb{F}_2^n$ are affinely
   equivalent.

## Main declarations

* `card_filter_dotProduct_eq_one`, `card_filter_dotProduct_eq_zero`,
  `card_filter_dotProduct_pair`, `card_filter_dotProduct_eq_one_and_eq_one`,
  `card_filter_dotProduct_eq_zero_and_eq_zero`,
  `sum_erase_zero_sum_filter_dotProduct_eq_one`,
  `sum_filter_dotProduct_eq_one_sum_filter_dotProduct_eq_one`.
* `finrank_evenZeroSumSubmodule_of_ncard_eleven_affineDim_seven`,
  `affineDim_eq_seven_of_ncard_eleven_basis`,
  `exists_vennCoord_ncard_eq_of_isQuadCap_eleven_dim_seven`,
  `vennCardMultiset_of_isQuadCap_eleven_dim_seven`,
  `affinelyEquivalent_of_isQuadCap_eleven_dim_seven`.
* `finrank_evenZeroSumSubmodule_of_ncard_twelve_affineDim_seven`,
  `affineDim_eq_seven_of_ncard_twelve_basis`,
  `exists_subspace_vennCoord_ncard_eq_of_isQuadCap_twelve_dim_seven`,
  `vennCardMultiset_of_isQuadCap_twelve_dim_seven`,
  `affinelyEquivalent_of_isQuadCap_twelve_dim_seven`.

## Source correspondence

Section 7 of `arXiv:2509.00556v1`:
* Subsection 7.2 (`11-caps of dimension 7`, Table `\label{dim7-11cap-templates}`,
  Figure `\label{dim7-11caps-Venn-counts}`, Table `\label{dim7-11caps-Venn-counts-table}`, and
  concluding uniqueness statement on line 2646):
  `finrank_evenZeroSumSubmodule_of_ncard_eleven_affineDim_seven`,
  `affineDim_eq_seven_of_ncard_eleven_basis`,
  `exists_vennCoord_ncard_eq_of_isQuadCap_eleven_dim_seven`,
  `vennCardMultiset_of_isQuadCap_eleven_dim_seven`,
  `affinelyEquivalent_of_isQuadCap_eleven_dim_seven`.
* Subsection 7.3 (`12-caps of dimension 7`, Table `\label{dim7-12cap-templates}`,
  Table `\label{dim7-12caps-Venn-counts-table}`, and concluding uniqueness statement on line 2719):
  `finrank_evenZeroSumSubmodule_of_ncard_twelve_affineDim_seven`,
  `affineDim_eq_seven_of_ncard_twelve_basis`,
  `exists_subspace_vennCoord_ncard_eq_of_isQuadCap_twelve_dim_seven`,
  `vennCardMultiset_of_isQuadCap_twelve_dim_seven`,
  `affinelyEquivalent_of_isQuadCap_twelve_dim_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_00556

open scoped BigOperators symmDiff Affine Papers.arxiv_2509_00556

/-! ### $\mathbb{F}_2$-Hyperplane Fiber Counts and Hadamard Inversion -/

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | 0 => Or.inl rfl | 1 => Or.inr rfl

private lemma zmod_two_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, h11, zero_smul]

private lemma card_univ_fin_zmod_two (r : ℕ) :
    (Finset.univ : Finset (Fin r → ZMod 2)).card = 2 ^ r := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma exists_coord_eq_one_of_ne_zero {r : ℕ} {u : Fin r → ZMod 2} (hu : u ≠ 0) :
    ∃ i : Fin r, u i = 1 := by
  by_contra! h
  apply hu
  ext i
  exact (zmod_two_eq_zero_or_one (u i)).elim id fun h1 ↦ False.elim (h i h1)

/-- For `1 ≤ r` and any nonzero vector `u : Fin r → ZMod 2`, the affine hyperplane
`{c | dotProduct u c = 1}` has cardinality `2 ^ (r - 1)`. -/
theorem card_filter_dotProduct_eq_one {r : ℕ} (hr : 1 ≤ r) {u : Fin r → ZMod 2} (hu : u ≠ 0) :
    (Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = 1).card = 2 ^ (r - 1) := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_eq_one_of_ne_zero hu
  let e₀ : Fin r → ZMod 2 := Pi.single i₀ 1
  have hue₀ : dotProduct u e₀ = 1 := by simp [e₀, hi₀]
  let F₀ := Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = 0
  let F₁ := Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = 1
  have hbij : F₀.card = F₁.card := by
    refine Finset.card_bij (fun c _ ↦ c + e₀) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun c hc ↦ ⟨c - e₀, ?_, sub_add_cancel c e₀⟩)
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, by rw [dotProduct_add, hc.2, hue₀, zero_add]⟩
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, by rw [dotProduct_sub, hc.2, hue₀, sub_self]⟩
  have hunion : F₀ ∪ F₁ = Finset.univ := by
    ext c
    simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod_two_eq_zero_or_one (dotProduct u c)
  have hdisj : Disjoint F₀ F₁ :=
    Finset.disjoint_left.mpr fun c hc₀ hc₁ ↦
      zero_ne_one ((Finset.mem_filter.mp hc₀).2.symm.trans (Finset.mem_filter.mp hc₁).2)
  have hsum : (F₀ ∪ F₁).card = F₀.card + F₁.card := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_univ_fin_zmod_two, hbij, ← two_mul] at hsum
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  change F₁.card = 2 ^ (r - 1)
  omega

/-- For `1 ≤ r` and any nonzero vector `u : Fin r → ZMod 2`, the linear hyperplane
`{c | dotProduct u c = 0}` has cardinality `2 ^ (r - 1)`. -/
theorem card_filter_dotProduct_eq_zero {r : ℕ} (hr : 1 ≤ r) {u : Fin r → ZMod 2} (hu : u ≠ 0) :
    (Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = 0).card = 2 ^ (r - 1) := by
  let F₀ := Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = 0
  let F₁ := Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = 1
  have hunion : F₀ ∪ F₁ = Finset.univ := by
    ext c
    simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod_two_eq_zero_or_one (dotProduct u c)
  have hdisj : Disjoint F₀ F₁ :=
    Finset.disjoint_left.mpr fun c hc₀ hc₁ ↦
      zero_ne_one ((Finset.mem_filter.mp hc₀).2.symm.trans (Finset.mem_filter.mp hc₁).2)
  have hsum : (F₀ ∪ F₁).card = F₀.card + F₁.card := Finset.card_union_of_disjoint hdisj
  have hF₁ : F₁.card = 2 ^ (r - 1) := card_filter_dotProduct_eq_one hr hu
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  rw [hunion, card_univ_fin_zmod_two, hpow, hF₁] at hsum
  change F₀.card = 2 ^ (r - 1)
  omega

private lemma exists_dotProduct_pair_eq {r : ℕ} {u v : Fin r → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) (a b : ZMod 2) :
    ∃ c₀ : Fin r → ZMod 2, dotProduct u c₀ = a ∧ dotProduct v c₀ = b := by
  obtain ⟨i, hi⟩ := exists_coord_eq_one_of_ne_zero hu
  obtain ⟨k, hk⟩ := exists_coord_eq_one_of_ne_zero hv
  have hdiff : ∃ j : Fin r, u j ≠ v j := by
    by_contra! hall
    exact huv (funext hall)
  obtain ⟨j, hj⟩ := hdiff
  have hbasis : ∃ c₁ c₂ : Fin r → ZMod 2,
      (dotProduct u c₁ = 1 ∧ dotProduct v c₁ = 0) ∧
      (dotProduct u c₂ = 0 ∧ dotProduct v c₂ = 1) := by
    rcases zmod_two_eq_zero_or_one (u j) with huj | huj <;>
      rcases zmod_two_eq_zero_or_one (v j) with hvj | hvj
    · exact False.elim (hj (huj.trans hvj.symm))
    · refine ⟨Pi.single i 1 + v i • Pi.single j 1, Pi.single j 1, ?_, ?_⟩
      · simp [dotProduct_add, dotProduct_smul, hi, huj, hvj, zmod_two_add_self]
      · simp [huj, hvj]
    · refine ⟨Pi.single j 1, Pi.single k 1 + u k • Pi.single j 1, ?_, ?_⟩
      · simp [huj, hvj]
      · simp [dotProduct_add, dotProduct_smul, hk, huj, hvj, zmod_two_add_self]
    · exact False.elim (hj (huj.trans hvj.symm))
  obtain ⟨c₁, c₂, ⟨hu₁, hv₁⟩, ⟨hu₂, hv₂⟩⟩ := hbasis
  refine ⟨a • c₁ + b • c₂, ?_, ?_⟩
  · simp [dotProduct_add, dotProduct_smul, hu₁, hu₂]
  · simp [dotProduct_add, dotProduct_smul, hv₁, hv₂]

/-- For `2 ≤ r` and distinct nonzero vectors `u, v : Fin r → ZMod 2`, every joint fiber
`{c | dotProduct u c = a ∧ dotProduct v c = b}` (`a, b : ZMod 2`) has cardinality `2 ^ (r - 2)`. -/
theorem card_filter_dotProduct_pair {r : ℕ} (hr : 2 ≤ r) {u v : Fin r → ZMod 2} (hu : u ≠ 0)
    (hv : v ≠ 0) (huv : u ≠ v) (a b : ZMod 2) :
    (Finset.univ.filter fun c : Fin r → ZMod 2 ↦
      dotProduct u c = a ∧ dotProduct v c = b).card = 2 ^ (r - 2) := by
  let F : ZMod 2 × ZMod 2 → Finset (Fin r → ZMod 2) := fun p ↦
    Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = p.1 ∧ dotProduct v c = p.2
  have hcard_eq : ∀ p : ZMod 2 × ZMod 2, (F p).card = (F (0, 0)).card := fun p ↦ by
    obtain ⟨c₀, huc₀, hvc₀⟩ := exists_dotProduct_pair_eq hu hv huv p.1 p.2
    symm
    refine Finset.card_bij (fun c _ ↦ c + c₀) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ add_right_cancel h) (fun c hc ↦ ⟨c - c₀, ?_, sub_add_cancel c c₀⟩)
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, by rw [dotProduct_add, hc.2.1, huc₀, zero_add],
        by rw [dotProduct_add, hc.2.2, hvc₀, zero_add]⟩
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, by rw [dotProduct_sub, hc.2.1, huc₀, sub_self],
        by rw [dotProduct_sub, hc.2.2, hvc₀, sub_self]⟩
  have hpart : (Finset.univ : Finset (Fin r → ZMod 2)).card =
      ∑ p : ZMod 2 × ZMod 2, (F p).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun c : Fin r → ZMod 2 ↦ (dotProduct u c, dotProduct v c))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card ?_
    ext c
    simp [F, Prod.ext_iff]
  have hcard4 : (Finset.univ : Finset (ZMod 2 × ZMod 2)).card = 4 := by decide
  have hsum4 : ∑ p : ZMod 2 × ZMod 2, (F p).card = 4 * (F (0, 0)).card := by
    rw [Finset.sum_congr rfl fun p _ ↦ hcard_eq p, Finset.sum_const, hcard4, smul_eq_mul]
  have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add]
    ring
  rw [card_univ_fin_zmod_two, hsum4, hpow] at hpart
  have h00 : (F (0, 0)).card = 2 ^ (r - 2) := by omega
  exact (hcard_eq (a, b)).trans h00

/-- For `2 ≤ r` and distinct nonzero vectors `u, v : Fin r → ZMod 2`, the affine codimension-2
slice `{c | dotProduct u c = 1 ∧ dotProduct v c = 1}` has cardinality `2 ^ (r - 2)`. -/
theorem card_filter_dotProduct_eq_one_and_eq_one {r : ℕ} (hr : 2 ≤ r) {u v : Fin r → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (Finset.univ.filter fun c : Fin r → ZMod 2 ↦
      dotProduct u c = 1 ∧ dotProduct v c = 1).card = 2 ^ (r - 2) :=
  card_filter_dotProduct_pair hr hu hv huv 1 1

/-- For `2 ≤ r` and distinct nonzero vectors `u, v : Fin r → ZMod 2`, the codimension-2 subspace
`{c | dotProduct u c = 0 ∧ dotProduct v c = 0}` has cardinality `2 ^ (r - 2)`. -/
theorem card_filter_dotProduct_eq_zero_and_eq_zero {r : ℕ} (hr : 2 ≤ r) {u v : Fin r → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (Finset.univ.filter fun c : Fin r → ZMod 2 ↦
      dotProduct u c = 0 ∧ dotProduct v c = 0).card = 2 ^ (r - 2) :=
  card_filter_dotProduct_pair hr hu hv huv 0 0

/-- First-moment hyperplane double-counting identity on `Fin r → ZMod 2` (`1 ≤ r`): summing the
affine hyperplane totals `∑_{u · c = 1} m u` over all nonzero `c` gives
`2 ^ (r - 1) * ∑_{u ≠ 0} m u`. -/
theorem sum_erase_zero_sum_filter_dotProduct_eq_one {r : ℕ} (hr : 1 ≤ r)
    (m : (Fin r → ZMod 2) → ℕ) :
    ∑ c ∈ Finset.univ.erase (0 : Fin r → ZMod 2),
      (∑ u ∈ Finset.univ.filter (fun u : Fin r → ZMod 2 ↦ dotProduct u c = 1), m u) =
      2 ^ (r - 1) * ∑ u ∈ Finset.univ.erase (0 : Fin r → ZMod 2), m u := by
  let s : (Fin r → ZMod 2) → ℕ := fun c ↦
    ∑ u ∈ Finset.univ.filter (fun u : Fin r → ZMod 2 ↦ dotProduct u c = 1), m u
  have hs0 : s 0 = 0 := by simp [s]
  have htot := Finset.add_sum_erase Finset.univ s (Finset.mem_univ (0 : Fin r → ZMod 2))
  rw [hs0, zero_add] at htot
  change ∑ c ∈ Finset.univ.erase 0, s c = _
  rw [htot]
  dsimp only [s]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ u : Fin r → ZMod 2,
      (∑ c : Fin r → ZMod 2, if dotProduct u c = 1 then m u else 0) =
        (Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct u c = 1).card * m u := fun u ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → ZMod 2))]
  have hu0 : (Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct 0 c = 1).card * m 0 = 0 := by
    simp
  rw [hu0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [card_filter_dotProduct_eq_one hr (Finset.ne_of_mem_erase hu)]

/-- Hadamard inversion identity on `Fin r → ZMod 2` (`2 ≤ r`): for any weight `m` and any nonzero
`u : Fin r → ZMod 2`, summing the hyperplane totals `∑_{v · c = 1} m v` over `{c | u · c = 1}`
equals `2 ^ (r - 2) * m u + 2 ^ (r - 2) * ∑_{v ≠ 0} m v`. -/
theorem sum_filter_dotProduct_eq_one_sum_filter_dotProduct_eq_one {r : ℕ} (hr : 2 ≤ r)
    (m : (Fin r → ZMod 2) → ℕ) {u : Fin r → ZMod 2} (hu : u ≠ 0) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin r → ZMod 2 ↦ dotProduct u c = 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin r → ZMod 2 ↦ dotProduct v c = 1), m v) =
      2 ^ (r - 2) * m u + 2 ^ (r - 2) * ∑ v ∈ Finset.univ.erase (0 : Fin r → ZMod 2), m v := by
  classical
  have hinner : ∀ c : Fin r → ZMod 2,
      (∑ v ∈ Finset.univ.filter (fun v : Fin r → ZMod 2 ↦ dotProduct v c = 1), m v) =
        ∑ v : Fin r → ZMod 2, if dotProduct v c = 1 then m v else 0 :=
    fun c ↦ Finset.sum_filter _ _
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hterm : ∀ v : Fin r → ZMod 2,
      (∑ c ∈ Finset.univ.filter (fun c : Fin r → ZMod 2 ↦ dotProduct u c = 1),
        if dotProduct v c = 1 then m v else 0) =
      (Finset.univ.filter fun c : Fin r → ZMod 2 ↦
        dotProduct u c = 1 ∧ dotProduct v c = 1).card * m v := fun v ↦ by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, smul_eq_mul]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → ZMod 2))]
  have hv0 : (Finset.univ.filter fun c : Fin r → ZMod 2 ↦
      dotProduct u c = 1 ∧ dotProduct 0 c = 1).card * m 0 = 0 := by simp
  rw [hv0, zero_add]
  have hsplit : ∀ v ∈ Finset.univ.erase (0 : Fin r → ZMod 2),
      (Finset.univ.filter fun c : Fin r → ZMod 2 ↦
        dotProduct u c = 1 ∧ dotProduct v c = 1).card * m v =
      (if v = u then 2 ^ (r - 2) * m u else 0) + 2 ^ (r - 2) * m v := by
    intro v hv
    have hv_ne : v ≠ 0 := Finset.ne_of_mem_erase hv
    by_cases hvu : v = u
    · subst hvu
      have hsame : (Finset.univ.filter fun c : Fin r → ZMod 2 ↦
          dotProduct v c = 1 ∧ dotProduct v c = 1) =
          Finset.univ.filter fun c : Fin r → ZMod 2 ↦ dotProduct v c = 1 := by
        ext c; simp
      have hpow : 2 ^ (r - 1) = 2 ^ (r - 2) + 2 ^ (r - 2) := by
        have hr1 : r - 1 = (r - 2) + 1 := by omega
        rw [hr1, pow_succ']; omega
      rw [hsame, card_filter_dotProduct_eq_one (by omega) hv_ne, hpow, add_mul]
      simp only [↓reduceIte]
    · simp only [hvu, ↓reduceIte, zero_add]
      rw [card_filter_dotProduct_eq_one_and_eq_one hr hu hv_ne (Ne.symm hvu)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu_mem : u ∈ Finset.univ.erase (0 : Fin r → ZMod 2) :=
    Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
  rw [Finset.sum_ite_eq' _ u _]
  simp only [hu_mem, ↓reduceIte]

/-! ### Shared Venn Sum and $\mathbb{F}_2$-Linear Transitivity Helpers -/

private lemma sum_vennCoord_ncard {n r : ℕ} {S : Set (Fin n → ZMod 2)}
    (bS : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S)) :
    ∑ u : Fin r → ZMod 2, (vennCoord bS u).ncard = S.ncard := by
  rw [Finset.sum_eq_multiset_sum, ← vennCardMultiset_eq_map_vennCoord bS,
    sum_vennCardMultiset, Nat.card_coe_set_eq]

private lemma sum_nat_eq_one_iff {α : Type*} [DecidableEq α] {A : Finset α} {f : α → ℕ} :
    ∑ x ∈ A, f x = 1 ↔ ∃ a ∈ A, ∀ x ∈ A, f x = if x = a then 1 else 0 := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have hex : ∃ a ∈ A, f a ≠ 0 := by
      by_contra! h0
      rw [Finset.sum_eq_zero h0] at h1
      exact Nat.zero_ne_one h1
    obtain ⟨a, ha, hfa⟩ := hex
    rw [← Finset.add_sum_erase _ _ ha] at h1
    have hfa1 : f a = 1 := by omega
    have hrest0 : ∑ x ∈ A.erase a, f x = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hrest0
    refine ⟨a, ha, fun x hx ↦ ?_⟩
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte, hfa1]
    · simp only [hxa, ↓reduceIte]
      exact hrest0 x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  · rintro ⟨a, ha, hf⟩
    rw [Finset.sum_congr rfl fun x hx ↦ hf x hx, Finset.sum_ite_eq' A a (fun _ ↦ 1)]
    simp only [ha, ↓reduceIte]

private lemma exists_linearEquiv_mem_iff_of_finrank_eq {r : ℕ}
    {U₁ U₂ : Submodule (ZMod 2) (Fin r → ZMod 2)}
    (hfr : Module.finrank (ZMod 2) U₁ = Module.finrank (ZMod 2) U₂) :
    ∃ e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2), ∀ u, e u ∈ U₂ ↔ u ∈ U₁ := by
  let f : U₁ ≃ₗ[ZMod 2] U₂ := LinearEquiv.ofFinrankEq U₁ U₂ hfr
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨e, fun u ↦ ⟨fun heu ↦ ?_, fun hu ↦ ?_⟩⟩
  · let x : U₁ := f.symm ⟨e u, heu⟩
    have hex : e x = e u := by
      rw [← he x]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨e u, heu⟩)
    rw [← e.injective hex]
    exact x.2
  · rw [← he ⟨u, hu⟩]
    exact (f ⟨u, hu⟩).2

private lemma exists_linearEquiv_dotProduct_eq {r : ℕ} {c₁ c₂ : Fin r → ZMod 2}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∃ e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2),
      ∀ u : Fin r → ZMod 2, dotProduct (e u) c₂ = dotProduct u c₁ := by
  let U₁ : Submodule (ZMod 2) (Fin r → ZMod 2) := Submodule.span (ZMod 2) {c₁}
  let U₂ : Submodule (ZMod 2) (Fin r → ZMod 2) := Submodule.span (ZMod 2) {c₂}
  have hfr : Module.finrank (ZMod 2) U₁ = Module.finrank (ZMod 2) U₂ := by
    rw [finrank_span_singleton hc₁, finrank_span_singleton hc₂]
  obtain ⟨g, hg⟩ := exists_linearEquiv_mem_iff_of_finrank_eq hfr
  have hgc₁ : g c₁ = c₂ := by
    have hmem : g c₁ ∈ U₂ := (hg c₁).mpr (Submodule.mem_span_singleton_self c₁)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · rw [zero_smul] at ha
      exact False.elim (hc₁ (g.injective (ha.symm.trans (map_zero g).symm)))
    · simpa using ha.symm
  let d := dotProductEquiv (ZMod 2) (Fin r)
  let e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
    d.trans (g.symm.dualMap.trans d.symm)
  refine ⟨e, fun u ↦ ?_⟩
  have hsymm : g.symm c₂ = c₁ := g.symm_apply_eq.mpr hgc₁.symm
  calc
    dotProduct (e u) c₂ = (d (e u)) c₂ := rfl
    _ = (g.symm.dualMap (d u)) c₂ := by simp [e]
    _ = (d u) (g.symm c₂) := rfl
    _ = dotProduct u c₁ := by rw [hsymm]; rfl

/-! ### Unconditional Venn Characterization and Uniqueness of 11-Caps of Dimension 7 -/

/-- Every 11-element subset `S ⊆ Fin n → ZMod 2` of affine dimension `7` has even zero-sum
subspace `evenZeroSumSubmodule S` of `ZMod 2`-dimension `3`. -/
theorem finrank_evenZeroSumSubmodule_of_ncard_eleven_affineDim_seven {n : ℕ}
    {S : Set (Fin n → ZMod 2)} (hSk : S.ncard = 11) (hSd : affineDim (ZMod 2) S = 7) :
    Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = 3 := by
  have hSne : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by omega)
  rw [finrank_evenZeroSumSubmodule S hSne, hSk, hSd]

/-- Every 11-element subset `S ⊆ Fin n → ZMod 2` whose even zero-sum subspace admits an ordered
basis indexed by `Fin 3` has affine dimension `7`. -/
theorem affineDim_eq_seven_of_ncard_eleven_basis {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hSk : S.ncard = 11) (bS : Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule S)) :
    affineDim (ZMod 2) S = 7 := by
  have hSne : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by omega)
  have hfr : Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = 3 := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hle := affineDim_add_one_le_ncard hSne
  have hdim := finrank_evenZeroSumSubmodule S hSne
  omega

/-- For any quad cap `S ⊆ Fin n → ZMod 2` of cardinality `11` and any ordered basis
`bS : Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule S)` (which automatically forces
`affineDim (ZMod 2) S = 7`), the isolated-point region `vennCoord bS 0` is empty and there exists
a nonzero vector `c₀ : Fin 3 → ZMod 2` such that `(vennCoord bS u).ncard = 2` when
`dotProduct u c₀ = 1` and `(vennCoord bS u).ncard = 1` when `u ≠ 0` and `dotProduct u c₀ = 0`. -/
theorem exists_vennCoord_ncard_eq_of_isQuadCap_eleven_dim_seven {n : ℕ}
    {S : Set (Fin n → ZMod 2)} (hScap : IsQuadCap S) (hSk : S.ncard = 11)
    (bS : Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule S)) :
    (vennCoord bS 0).ncard = 0 ∧ ∃ c₀ : Fin 3 → ZMod 2, c₀ ≠ 0 ∧
      ∀ u : Fin 3 → ZMod 2, u ≠ 0 →
        (vennCoord bS u).ncard = if dotProduct u c₀ = 1 then 2 else 1 := by
  classical
  let m : (Fin 3 → ZMod 2) → ℕ := fun u ↦ (vennCoord bS u).ncard
  let s : (Fin 3 → ZMod 2) → ℕ := fun c ↦
    ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → ZMod 2 ↦ dotProduct u c = 1), m u
  have htot : m 0 + ∑ u ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), m u = 11 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2))]
    exact (sum_vennCoord_ncard bS).trans hSk
  have hm1 : ∑ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), s c =
      4 * ∑ u ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), m u :=
    sum_erase_zero_sum_filter_dotProduct_eq_one (by decide : 1 ≤ 3) m
  have hs6 : ∀ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), 6 ≤ s c := fun c hc ↦
    (isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord bS).mp hScap c
      (Finset.ne_of_mem_erase hc)
  have hcard7 : (Finset.univ.erase (0 : Fin 3 → ZMod 2)).card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ_fin_zmod_two]
    rfl
  have hlow : 42 ≤ ∑ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), s c := by
    calc 42 = (Finset.univ.erase (0 : Fin 3 → ZMod 2)).card * 6 := by rw [hcard7]
      _ = ∑ _ ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), 6 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), s c := Finset.sum_le_sum hs6
  have hm0 : m 0 = 0 := by omega
  have hsum_m : ∑ u ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), m u = 11 := by omega
  have hsum_s : ∑ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), s c = 44 := by omega
  let t : (Fin 3 → ZMod 2) → ℕ := fun c ↦ (s c - 6) / 2
  have hst : ∀ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), s c = 6 + 2 * t c := fun c hc ↦ by
    have h6 := hs6 c hc
    obtain ⟨k, hk⟩ := even_sum_vennCoord_ncard_of_dotProduct_eq_one bS c
    change s c = k + k at hk
    dsimp only [t]
    omega
  have hsum_t : ∑ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), t c = 1 := by
    have hdecomp : ∑ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), s c =
        42 + 2 * ∑ c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), t c := by
      rw [Finset.sum_congr rfl hst, Finset.sum_add_distrib, Finset.sum_const, hcard7, smul_eq_mul,
        ← Finset.mul_sum]
    omega
  obtain ⟨c₀, hc₀_mem, ht_eq⟩ := sum_nat_eq_one_iff.mp hsum_t
  have hc₀_ne : c₀ ≠ 0 := Finset.ne_of_mem_erase hc₀_mem
  refine ⟨hm0, c₀, hc₀_ne, fun u hu ↦ ?_⟩
  have hhad := sum_filter_dotProduct_eq_one_sum_filter_dotProduct_eq_one (by decide : 2 ≤ 3) m hu
  change ∑ c ∈ Finset.univ.filter (fun c : Fin 3 → ZMod 2 ↦ dotProduct u c = 1), s c =
    2 ^ (3 - 2) * m u + 2 ^ (3 - 2) * ∑ v ∈ Finset.univ.erase 0, m v at hhad
  rw [hsum_m] at hhad
  have hcard4 : (Finset.univ.filter fun c : Fin 3 → ZMod 2 ↦ dotProduct u c = 1).card = 4 :=
    card_filter_dotProduct_eq_one (by decide : 1 ≤ 3) hu
  have hfilt_s : ∀ c ∈ Finset.univ.filter (fun c : Fin 3 → ZMod 2 ↦ dotProduct u c = 1),
      s c = 6 + (if c = c₀ then 2 else 0) := fun c hc ↦ by
    have hc_ne : c ≠ 0 := by
      intro h0
      have h1 := (Finset.mem_filter.mp hc).2
      rw [h0, dotProduct_zero] at h1
      exact zero_ne_one h1
    have hc_er : c ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2) :=
      Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ c⟩
    rw [hst c hc_er, ht_eq c hc_er]
    split_ifs <;> omega
  have hlhs : ∑ c ∈ Finset.univ.filter (fun c : Fin 3 → ZMod 2 ↦ dotProduct u c = 1), s c =
      24 + if dotProduct u c₀ = 1 then 2 else 0 := by
    rw [Finset.sum_congr rfl hfilt_s, Finset.sum_add_distrib, Finset.sum_const, hcard4,
      smul_eq_mul, Finset.sum_ite_eq' _ c₀ (fun _ ↦ 2)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hlhs] at hhad
  change m u = if dotProduct u c₀ = 1 then 2 else 1
  split_ifs at hhad ⊢ <;> omega

/-- Every quad cap `S ⊆ Fin n → ZMod 2` of cardinality `11` and affine dimension `7` has Venn
cardinality multiset `{0, 1, 1, 1, 2, 2, 2, 2}`. -/
theorem vennCardMultiset_of_isQuadCap_eleven_dim_seven {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hScap : IsQuadCap S) (hSk : S.ncard = 11) (hSd : affineDim (ZMod 2) S = 7) :
    vennCardMultiset (evenZeroSumSubmodule S) = {0, 1, 1, 1, 2, 2, 2, 2} := by
  classical
  have hfr := finrank_evenZeroSumSubmodule_of_ncard_eleven_affineDim_seven hSk hSd
  let bS := Module.finBasisOfFinrankEq (ZMod 2) (evenZeroSumSubmodule S) hfr
  obtain ⟨hm0, c₀, hc₀, hmu⟩ :=
    exists_vennCoord_ncard_eq_of_isQuadCap_eleven_dim_seven hScap hSk bS
  rw [vennCardMultiset_eq_map_vennCoord bS, Multiset.ext]
  intro k
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  have h1 : (Finset.univ.filter fun u : Fin 3 → ZMod 2 ↦ dotProduct c₀ u = 1).card = 4 :=
    card_filter_dotProduct_eq_one (by decide : 1 ≤ 3) hc₀
  have h0 : (Finset.univ.filter fun u : Fin 3 → ZMod 2 ↦ dotProduct c₀ u = 0).card = 4 :=
    card_filter_dotProduct_eq_zero (by decide : 1 ≤ 3) hc₀
  by_cases hk0 : k = 0
  · subst hk0
    have hset : (Finset.univ.filter fun a : Fin 3 → ZMod 2 ↦ 0 = (vennCoord bS a).ncard) = {0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hu : u = 0
      · subst hu; rw [hm0]; simp
      · simp only [hu, iff_false, hmu u hu]
        split_ifs <;> decide
    rw [hset, Finset.card_singleton]
    decide
  by_cases hk1 : k = 1
  · subst hk1
    have hset : (Finset.univ.filter fun a : Fin 3 → ZMod 2 ↦ 1 = (vennCoord bS a).ncard) =
        (Finset.univ.filter fun u : Fin 3 → ZMod 2 ↦ dotProduct c₀ u = 0).erase 0 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, dotProduct_comm c₀]
      by_cases hu : u = 0
      · subst hu; rw [hm0]; simp
      · rw [hmu u hu]
        rcases zmod_two_eq_zero_or_one (dotProduct u c₀) with hd | hd <;> simp [hd, hu]
    have h0mem : (0 : Fin 3 → ZMod 2) ∈
        Finset.univ.filter fun u : Fin 3 → ZMod 2 ↦ dotProduct c₀ u = 0 := by simp
    rw [hset, Finset.card_erase_of_mem h0mem, h0]
    decide
  by_cases hk2 : k = 2
  · subst hk2
    have hset : (Finset.univ.filter fun a : Fin 3 → ZMod 2 ↦ 2 = (vennCoord bS a).ncard) =
        Finset.univ.filter fun u : Fin 3 → ZMod 2 ↦ dotProduct c₀ u = 1 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct_comm c₀]
      by_cases hu : u = 0
      · subst hu; rw [hm0]; simp
      · rw [hmu u hu]
        rcases zmod_two_eq_zero_or_one (dotProduct u c₀) with hd | hd <;> simp [hd]
    rw [hset, h1]
    decide
  · have hset : (Finset.univ.filter fun a : Fin 3 → ZMod 2 ↦ k = (vennCoord bS a).ncard) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases hu : u = 0
      · subst hu; rw [hm0]; exact hk0
      · rw [hmu u hu]; split_ifs <;> assumption
    have hrhs : Multiset.count k ({0, 1, 1, 1, 2, 2, 2, 2} : Multiset ℕ) = 0 := by
      rw [Multiset.count_eq_zero]
      simp [hk0, hk1, hk2]
    rw [hset, Finset.card_empty, hrhs]

/-- Any two quad caps `S, T ⊆ Fin n → ZMod 2` of cardinality `11` and affine dimension `7` are
affinely equivalent over `ZMod 2`. -/
theorem affinelyEquivalent_of_isQuadCap_eleven_dim_seven {n : ℕ}
    {S T : Set (Fin n → ZMod 2)} (hScap : IsQuadCap S) (hSk : S.ncard = 11)
    (hSd : affineDim (ZMod 2) S = 7) (hTcap : IsQuadCap T) (hTk : T.ncard = 11)
    (hTd : affineDim (ZMod 2) T = 7) : AffinelyEquivalent (ZMod 2) S T := by
  have hfrS := finrank_evenZeroSumSubmodule_of_ncard_eleven_affineDim_seven hSk hSd
  have hfrT := finrank_evenZeroSumSubmodule_of_ncard_eleven_affineDim_seven hTk hTd
  let bS := Module.finBasisOfFinrankEq (ZMod 2) (evenZeroSumSubmodule S) hfrS
  let bT := Module.finBasisOfFinrankEq (ZMod 2) (evenZeroSumSubmodule T) hfrT
  obtain ⟨hmS0, c₁, hc₁, hmS⟩ :=
    exists_vennCoord_ncard_eq_of_isQuadCap_eleven_dim_seven hScap hSk bS
  obtain ⟨hmT0, c₂, hc₂, hmT⟩ :=
    exists_vennCoord_ncard_eq_of_isQuadCap_eleven_dim_seven hTcap hTk bT
  obtain ⟨e, he⟩ := exists_linearEquiv_dotProduct_eq hc₁ hc₂
  rw [affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard bS bT]
  refine ⟨e, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu
    rw [map_zero, hmT0, hmS0]
  · have heu : e u ≠ 0 := fun h0 ↦ hu (e.injective (h0.trans (map_zero e).symm))
    rw [hmT (e u) heu, hmS u hu, he u]

/-! ### Unconditional Venn Characterization and Uniqueness of 12-Caps of Dimension 7 -/

/-- Every 12-element subset `S ⊆ Fin n → ZMod 2` of affine dimension `7` has even zero-sum
subspace `evenZeroSumSubmodule S` of `ZMod 2`-dimension `4`. -/
theorem finrank_evenZeroSumSubmodule_of_ncard_twelve_affineDim_seven {n : ℕ}
    {S : Set (Fin n → ZMod 2)} (hSk : S.ncard = 12) (hSd : affineDim (ZMod 2) S = 7) :
    Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = 4 := by
  have hSne : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by omega)
  rw [finrank_evenZeroSumSubmodule S hSne, hSk, hSd]

/-- Every 12-element subset `S ⊆ Fin n → ZMod 2` whose even zero-sum subspace admits an ordered
basis indexed by `Fin 4` has affine dimension `7`. -/
theorem affineDim_eq_seven_of_ncard_twelve_basis {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hSk : S.ncard = 12) (bS : Module.Basis (Fin 4) (ZMod 2) (evenZeroSumSubmodule S)) :
    affineDim (ZMod 2) S = 7 := by
  have hSne : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by omega)
  have hfr : Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = 4 := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hle := affineDim_add_one_le_ncard hSne
  have hdim := finrank_evenZeroSumSubmodule S hSne
  omega

private lemma exists_zero_sum_triple_of_sum_eq_three {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {t : V → ℕ} (ht0 : t 0 = 0)
    (hsum : ∑ c : V, t c = 3) (hzsum : ∑ c : V, (t c : ZMod 2) • c = 0) :
    ∃ c₁ c₂ c₃ : V, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ c₃ = c₁ + c₂ ∧
      ∀ c : V, t c = if c ∈ ({c₁, c₂, c₃} : Finset V) then 1 else 0 := by
  have hle1 : ∀ c : V, t c ≤ 1 := by
    intro c₁
    by_contra! hgt
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ by rw [h0, ht0] at hgt; omega
    have her1 := Finset.add_sum_erase Finset.univ t (Finset.mem_univ c₁)
    rw [hsum] at her1
    rcases (show (t c₁ = 3 ∧ ∑ x ∈ Finset.univ.erase c₁, t x = 0) ∨
        (t c₁ = 2 ∧ ∑ x ∈ Finset.univ.erase c₁, t x = 1) by omega) with
      ⟨ht3, hrest0⟩ | ⟨ht2, hrest1⟩
    · rw [Finset.sum_eq_zero_iff] at hrest0
      have hz := Finset.add_sum_erase Finset.univ (fun c : V ↦ (t c : ZMod 2) • c)
        (Finset.mem_univ c₁)
      rw [hzsum, ht3, Finset.sum_eq_zero fun x hx ↦ by rw [hrest0 x hx, Nat.cast_zero, zero_smul],
        add_zero] at hz
      have h31 : ((3 : ℕ) : ZMod 2) = 1 := by decide
      rw [h31, one_smul] at hz
      exact hc₁0 hz
    · obtain ⟨c₂, hc₂_mem, htc₂⟩ := sum_nat_eq_one_iff.mp hrest1
      have hc₂_val : t c₂ = 1 := by
        rw [htc₂ c₂ hc₂_mem]
        simp only [↓reduceIte]
      have hc₂0 : c₂ ≠ 0 := fun h0 ↦ by rw [h0, ht0] at hc₂_val; exact Nat.zero_ne_one hc₂_val
      have hz := Finset.add_sum_erase Finset.univ (fun c : V ↦ (t c : ZMod 2) • c)
        (Finset.mem_univ c₁)
      rw [← Finset.add_sum_erase (Finset.univ.erase c₁) _ hc₂_mem] at hz
      have hrest0 : ∑ x ∈ (Finset.univ.erase c₁).erase c₂, (t x : ZMod 2) • x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx_er := Finset.mem_of_mem_erase hx
          have hxc₂ := Finset.ne_of_mem_erase hx
          rw [htc₂ x hx_er]
          simp only [hxc₂, ↓reduceIte, Nat.cast_zero, zero_smul]
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hzsum, ht2, h20, zero_smul, zero_add, hc₂_val, Nat.cast_one, one_smul, hrest0,
        add_zero] at hz
      exact hc₂0 hz
  let S_t : Finset V := Finset.univ.filter fun c : V ↦ t c ≠ 0
  have ht_St : ∀ c : V, t c = if c ∈ S_t then 1 else 0 := fun c ↦ by
    simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := hle1 c
    by_cases hc : t c = 0
    · simp [hc]
    · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte]; omega
  have hcard3 : S_t.card = 3 := by
    have hs := hsum
    rw [Finset.sum_congr rfl fun c _ ↦ ht_St c, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one] at hs
    exact hs
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hSt_eq⟩ := Finset.card_eq_three.mp hcard3
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    have hm : (0 : V) ∈ S_t := h0 ▸ hSt_eq ▸ by simp
    exact (Finset.mem_filter.mp hm).2 ht0
  have hc₂0 : c₂ ≠ 0 := by
    intro h0
    have hm : (0 : V) ∈ S_t := h0 ▸ hSt_eq ▸ by simp
    exact (Finset.mem_filter.mp hm).2 ht0
  have hsum_c : c₁ + c₂ + c₃ = 0 := by
    have hz := hzsum
    have hterm : ∀ c : V, (t c : ZMod 2) • c = if c ∈ S_t then c else 0 := fun c ↦ by
      rw [ht_St c]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hSt_eq,
      Finset.sum_insert (by simp [hc₁₂, hc₁₃]), Finset.sum_insert (by simp [hc₂₃]),
      Finset.sum_singleton, ← add_assoc] at hz
    exact hz
  have hc₃_eq : c₃ = c₁ + c₂ := by
    calc c₃ = (c₁ + c₂ + c₃) + (c₁ + c₂) := by
          rw [show (c₁ + c₂ + c₃) + (c₁ + c₂) = ((c₁ + c₂) + (c₁ + c₂)) + c₃ by abel,
            zmod_two_add_self, zero_add]
      _ = c₁ + c₂ := by rw [hsum_c, zero_add]
  refine ⟨c₁, c₂, c₃, hc₁0, hc₂0, hc₁₂, hc₁₃, hc₂₃, hc₃_eq, fun c ↦ ?_⟩
  rw [ht_St c, hSt_eq]

/-- For any quad cap `S ⊆ Fin n → ZMod 2` of cardinality `12` and any ordered basis
`bS : Module.Basis (Fin 4) (ZMod 2) (evenZeroSumSubmodule S)` (which automatically forces
`affineDim (ZMod 2) S = 7`), there exists a `2`-dimensional subspace `U` of `Fin 4 → ZMod 2` such
that `(vennCoord bS u).ncard = 0` for `u ∈ U` and `(vennCoord bS u).ncard = 1` for `u ∉ U`. -/
theorem exists_subspace_vennCoord_ncard_eq_of_isQuadCap_twelve_dim_seven {n : ℕ}
    {S : Set (Fin n → ZMod 2)} (hScap : IsQuadCap S) (hSk : S.ncard = 12)
    (bS : Module.Basis (Fin 4) (ZMod 2) (evenZeroSumSubmodule S)) :
    ∃ U : Submodule (ZMod 2) (Fin 4 → ZMod 2), Module.finrank (ZMod 2) U = 2 ∧
      ∀ u : Fin 4 → ZMod 2, (vennCoord bS u).ncard =
        by classical exact if u ∈ U then 0 else 1 := by
  classical
  let m : (Fin 4 → ZMod 2) → ℕ := fun u ↦ (vennCoord bS u).ncard
  let s : (Fin 4 → ZMod 2) → ℕ := fun c ↦
    ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → ZMod 2 ↦ dotProduct u c = 1), m u
  have htot : m 0 + ∑ u ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), m u = 12 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4 → ZMod 2))]
    exact (sum_vennCoord_ncard bS).trans hSk
  have hm1 : ∑ c ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), s c =
      8 * ∑ u ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), m u :=
    sum_erase_zero_sum_filter_dotProduct_eq_one (by decide : 1 ≤ 4) m
  have hs6 : ∀ c ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), 6 ≤ s c := fun c hc ↦
    (isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord bS).mp hScap c
      (Finset.ne_of_mem_erase hc)
  have hcard15 : (Finset.univ.erase (0 : Fin 4 → ZMod 2)).card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ_fin_zmod_two]
    rfl
  have hlow : 90 ≤ ∑ c ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), s c := by
    calc 90 = (Finset.univ.erase (0 : Fin 4 → ZMod 2)).card * 6 := by rw [hcard15]
      _ = ∑ _ ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), 6 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), s c := Finset.sum_le_sum hs6
  have hm0 : m 0 = 0 := by omega
  have hsum_m : ∑ u ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), m u = 12 := by omega
  have hsum_s : ∑ c ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), s c = 96 := by omega
  let t : (Fin 4 → ZMod 2) → ℕ := fun c ↦ if c = 0 then 0 else (s c - 6) / 2
  have ht0 : t 0 = 0 := by simp [t]
  have hst : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → s c = 6 + 2 * t c := fun c hc ↦ by
    have h6 := hs6 c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    obtain ⟨k, hk⟩ := even_sum_vennCoord_ncard_of_dotProduct_eq_one bS c
    change s c = k + k at hk
    simp only [t, hc, ↓reduceIte]
    omega
  have hsum_t : ∑ c : Fin 4 → ZMod 2, t c = 3 := by
    have her : ∑ c ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), s c =
        90 + 2 * ∑ c ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), t c := by
      rw [Finset.sum_congr rfl (fun c hc ↦ hst c (Finset.ne_of_mem_erase hc)),
        Finset.sum_add_distrib, Finset.sum_const, hcard15, smul_eq_mul, ← Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4 → ZMod 2)), ht0, zero_add]
    omega
  have h2m : ∀ u : Fin 4 → ZMod 2,
      2 * m u = ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → ZMod 2 ↦ dotProduct u c = 1), t c := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [hm0]
    · have hhad := sum_filter_dotProduct_eq_one_sum_filter_dotProduct_eq_one (by decide : 2 ≤ 4)
        m hu
      change ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → ZMod 2 ↦ dotProduct u c = 1), s c =
        2 ^ (4 - 2) * m u + 2 ^ (4 - 2) * ∑ v ∈ Finset.univ.erase 0, m v at hhad
      rw [hsum_m] at hhad
      have hcard8 : (Finset.univ.filter fun c : Fin 4 → ZMod 2 ↦ dotProduct u c = 1).card = 8 :=
        card_filter_dotProduct_eq_one (by decide : 1 ≤ 4) hu
      have hfilt_s : ∀ c ∈ Finset.univ.filter (fun c : Fin 4 → ZMod 2 ↦ dotProduct u c = 1),
          s c = 6 + 2 * t c := fun c hc ↦
        hst c fun h0 ↦ by
          have h1 := (Finset.mem_filter.mp hc).2
          rw [h0, dotProduct_zero] at h1
          exact zero_ne_one h1
      rw [Finset.sum_congr rfl hfilt_s, Finset.sum_add_distrib, Finset.sum_const, hcard8,
        smul_eq_mul, ← Finset.mul_sum] at hhad
      omega
  have hzsum : ∑ c : Fin 4 → ZMod 2, (t c : ZMod 2) • c = 0 := by
    ext i
    have hdot : dotProduct (Pi.single i 1) (∑ c : Fin 4 → ZMod 2, (t c : ZMod 2) • c) = 0 := by
      rw [dotProduct_sum]
      have hterm : ∀ c : Fin 4 → ZMod 2,
          dotProduct (Pi.single i 1) ((t c : ZMod 2) • c) =
            if dotProduct (Pi.single i 1) c = 1 then (t c : ZMod 2) else 0 := fun c ↦ by
        rw [dotProduct_smul, smul_eq_mul]
        rcases zmod_two_eq_zero_or_one (dotProduct (Pi.single i 1) c) with hd | hd <;> simp [hd]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_filter, ← Nat.cast_sum,
        ← h2m (Pi.single i 1), Nat.cast_mul]
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    simpa using hdot
  obtain ⟨c₁, c₂, c₃, hc₁0, hc₂0, hc₁₂, hc₁₃, hc₂₃, hc₃_eq, ht_eq⟩ :=
    exists_zero_sum_triple_of_sum_eq_three ht0 hsum_t hzsum
  let φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    (dotProductEquiv (ZMod 2) (Fin 4) c₁).prod (dotProductEquiv (ZMod 2) (Fin 4) c₂)
  let U : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker φ
  have hmemU : ∀ u : Fin 4 → ZMod 2, u ∈ U ↔ dotProduct u c₁ = 0 ∧ dotProduct u c₂ = 0 := by
    intro u
    simp [U, φ, dotProduct_comm]
  have hcardU : Fintype.card U = 4 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ u ∈ U) =
        Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦
          dotProduct c₁ u = 0 ∧ dotProduct c₂ u = 0 := by
      ext u; simp [hmemU u, dotProduct_comm]
    rw [hfilt]
    exact card_filter_dotProduct_eq_zero_and_eq_zero (by decide : 2 ≤ 4) hc₁0 hc₂0 hc₁₂
  have hfrU : Module.finrank (ZMod 2) U = 2 := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    rw [hcardU, ZMod.card] at hpow
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow.symm
  refine ⟨U, hfrU, fun u ↦ ?_⟩
  have hu2m := h2m u
  have hsum3 : ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → ZMod 2 ↦ dotProduct u c = 1), t c =
      (if dotProduct u c₁ = 1 then 1 else 0) + (if dotProduct u c₂ = 1 then 1 else 0) +
        (if dotProduct u c₃ = 1 then 1 else 0) := by
    simp_rw [ht_eq]
    rw [Finset.sum_filter]
    have hswap : ∀ c : Fin 4 → ZMod 2,
        (if dotProduct u c = 1 then if c ∈ ({c₁, c₂, c₃} : Finset _) then 1 else 0 else 0) =
          if c ∈ ({c₁, c₂, c₃} : Finset _) then if dotProduct u c = 1 then 1 else 0 else 0 := by
      intro c; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun c _ ↦ hswap c, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_insert (by simp [hc₁₂, hc₁₃]), Finset.sum_insert (by simp [hc₂₃]),
      Finset.sum_singleton, add_assoc]
  rw [hsum3, hc₃_eq, dotProduct_add] at hu2m
  change m u = _
  have huU := hmemU u
  rcases zmod_two_eq_zero_or_one (dotProduct u c₁) with ha | ha <;>
    rcases zmod_two_eq_zero_or_one (dotProduct u c₂) with hb | hb
  · have hmem : u ∈ U := huU.mpr ⟨ha, hb⟩
    simp only [hmem, ↓reduceIte]
    rw [ha, hb] at hu2m
    simp only [zero_ne_one, ↓reduceIte, add_zero] at hu2m
    omega
  · have hmem : u ∉ U := fun h ↦ zero_ne_one ((huU.mp h).2.symm.trans hb)
    simp only [hmem, ↓reduceIte]
    rw [ha, hb] at hu2m
    simp only [zero_ne_one, ↓reduceIte, zero_add] at hu2m
    omega
  · have hmem : u ∉ U := fun h ↦ zero_ne_one ((huU.mp h).1.symm.trans ha)
    simp only [hmem, ↓reduceIte]
    rw [ha, hb] at hu2m
    simp only [zero_ne_one, ↓reduceIte, add_zero] at hu2m
    omega
  · have hmem : u ∉ U := fun h ↦ zero_ne_one ((huU.mp h).1.symm.trans ha)
    simp only [hmem, ↓reduceIte]
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    rw [ha, hb, h11] at hu2m
    simp only [zero_ne_one, ↓reduceIte, add_zero] at hu2m
    omega

/-- Every quad cap `S ⊆ Fin n → ZMod 2` of cardinality `12` and affine dimension `7` has Venn
cardinality multiset consisting of `4` zeros and `12` ones. -/
theorem vennCardMultiset_of_isQuadCap_twelve_dim_seven {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hScap : IsQuadCap S) (hSk : S.ncard = 12) (hSd : affineDim (ZMod 2) S = 7) :
    vennCardMultiset (evenZeroSumSubmodule S) =
      Multiset.replicate 4 0 + Multiset.replicate 12 1 := by
  classical
  have hfr := finrank_evenZeroSumSubmodule_of_ncard_twelve_affineDim_seven hSk hSd
  let bS := Module.finBasisOfFinrankEq (ZMod 2) (evenZeroSumSubmodule S) hfr
  obtain ⟨U, hfrU, hmu⟩ :=
    exists_subspace_vennCoord_ncard_eq_of_isQuadCap_twelve_dim_seven hScap hSk bS
  have hcardU : (Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ u ∈ U).card = 4 := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card, hfrU]
    rfl
  have hcardU_compl : (Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ u ∉ U).card = 12 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun u : Fin 4 → ZMod 2 ↦ u ∈ U)
    rw [hcardU, card_univ_fin_zmod_two] at hsum
    omega
  rw [vennCardMultiset_eq_map_vennCoord bS, Multiset.ext]
  intro k
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Multiset.count_add,
    Multiset.count_replicate, Multiset.count_replicate]
  by_cases hk0 : k = 0
  · subst hk0
    have hset : (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦ 0 = (vennCoord bS a).ncard) =
        Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ u ∈ U := by
      ext u; simp [hmu u]
    rw [hset, hcardU]
    simp
  by_cases hk1 : k = 1
  · subst hk1
    have hset : (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦ 1 = (vennCoord bS a).ncard) =
        Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ u ∉ U := by
      ext u; simp [hmu u]
    rw [hset, hcardU_compl]
    simp
  · have hset : (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦ k = (vennCoord bS a).ncard) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        hmu u]
      split_ifs <;> assumption
    rw [hset, Finset.card_empty]
    simp [Ne.symm hk0, Ne.symm hk1]

/-- Any two quad caps `S, T ⊆ Fin n → ZMod 2` of cardinality `12` and affine dimension `7` are
affinely equivalent over `ZMod 2`. -/
theorem affinelyEquivalent_of_isQuadCap_twelve_dim_seven {n : ℕ}
    {S T : Set (Fin n → ZMod 2)} (hScap : IsQuadCap S) (hSk : S.ncard = 12)
    (hSd : affineDim (ZMod 2) S = 7) (hTcap : IsQuadCap T) (hTk : T.ncard = 12)
    (hTd : affineDim (ZMod 2) T = 7) : AffinelyEquivalent (ZMod 2) S T := by
  classical
  have hfrS := finrank_evenZeroSumSubmodule_of_ncard_twelve_affineDim_seven hSk hSd
  have hfrT := finrank_evenZeroSumSubmodule_of_ncard_twelve_affineDim_seven hTk hTd
  let bS := Module.finBasisOfFinrankEq (ZMod 2) (evenZeroSumSubmodule S) hfrS
  let bT := Module.finBasisOfFinrankEq (ZMod 2) (evenZeroSumSubmodule T) hfrT
  obtain ⟨U₁, hfrU₁, hmS⟩ :=
    exists_subspace_vennCoord_ncard_eq_of_isQuadCap_twelve_dim_seven hScap hSk bS
  obtain ⟨U₂, hfrU₂, hmT⟩ :=
    exists_subspace_vennCoord_ncard_eq_of_isQuadCap_twelve_dim_seven hTcap hTk bT
  obtain ⟨e, he⟩ := exists_linearEquiv_mem_iff_of_finrank_eq (hfrU₁.trans hfrU₂.symm)
  rw [affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard bS bT]
  refine ⟨e, fun u ↦ ?_⟩
  rw [hmT (e u), hmS u]
  simp only [he u]

end Papers.arxiv_2509_00556

end
