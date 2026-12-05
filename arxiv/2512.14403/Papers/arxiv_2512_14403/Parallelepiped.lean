module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2512_14403.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Freiman Constant and Parallelepiped Dimension API

Basic algebraic bounds for the exponential Freiman constant $C_d$ (`expFreimanConst`) and
combinatorial/linear-algebraic properties of `parallelepipedVertices`, `ContainsParallelepiped`,
and `expFreimanDim` in *On exponential Freiman dimension* (`arXiv:2512.14403`).

## Main declarations

* `Papers.arxiv_2512_14403.expFreimanConst_of_le_five`,
  `Papers.arxiv_2512_14403.expFreimanConst_two_mul`,
  `Papers.arxiv_2512_14403.expFreimanConst_two_mul_add_one`: closed-form branches of $C_d$.
* `Papers.arxiv_2512_14403.expFreimanConst_pos`,
  `Papers.arxiv_2512_14403.expFreimanConst_le_two_mul_three_halves`,
  `Papers.arxiv_2512_14403.expFreimanConst_le_two_pow`: positivity and upper bounds $C_d \le
  2(3/2)^{d-1} \le 2^d$.
* `Papers.arxiv_2512_14403.parallelepipedVertices_card`: non-degenerate $d$-parallelepipeds
  have $2^d$ distinct vertices.
* `Papers.arxiv_2512_14403.ContainsParallelepiped.of_le`,
  `Papers.arxiv_2512_14403.ContainsParallelepiped.map_linearEquiv`,
  `Papers.arxiv_2512_14403.two_pow_le_card_of_containsParallelepiped`: monotonicity, linear
  invariance, and cardinality bound $|A| \ge 2^d$.
* `Papers.arxiv_2512_14403.le_expFreimanDim_of_containsParallelepiped`,
  `Papers.arxiv_2512_14403.containsParallelepiped_of_le_expFreimanDim`,
  `Papers.arxiv_2512_14403.expFreimanDim_eq_iff`,
  `Papers.arxiv_2512_14403.expFreimanDim_le_finrank`: characterization and finite-dimensional
  upper bound $\dim_{\mathrm{EF}}(A) \le \dim_{\mathbb{R}}(E)$.

## Source correspondence

From `A+A_cubes_arxiv.tex`:
* Section 1 (`\label{thm:Cd-main}`, lines 251--270): `expFreimanConst`, `ContainsParallelepiped`,
  and `expFreimanDim` properties.
-/

public section

namespace Papers.arxiv_2512_14403

/-! ### Exponential Freiman Constant $C_d$ -/

/-- For $d \le 5$, $C_d = 2 (3/2)^{d - 1}$. -/
theorem expFreimanConst_of_le_five {d : ℕ} (hd : d ≤ 5) :
    expFreimanConst d = 2 * ((3 : ℝ) / 2) ^ (d - 1) := by
  rw [expFreimanConst_def]
  split_ifs
  rfl

/-- For even $d = 2m$ with $m \ge 3$, $C_{2m} = 2^{m + 1} - 1$. -/
theorem expFreimanConst_two_mul {m : ℕ} (hm : 3 ≤ m) :
    expFreimanConst (2 * m) = (2 : ℝ) ^ (m + 1) - 1 := by
  rw [expFreimanConst_def]
  split_ifs with h1 h2
  · omega
  · rw [show 2 * m / 2 = m by omega]
  · exact False.elim (h2 ⟨m, two_mul m⟩)

/-- For odd $d = 2m + 1$ with $m \ge 3$, $C_{2m + 1} = 3 \cdot 2^m - 3/2$. -/
theorem expFreimanConst_two_mul_add_one {m : ℕ} (hm : 3 ≤ m) :
    expFreimanConst (2 * m + 1) = 3 * (2 : ℝ) ^ m - 3 / 2 := by
  rw [expFreimanConst_def]
  split_ifs with h1 h2
  · omega
  · exfalso
    rcases h2 with ⟨k, hk⟩
    omega
  · rw [show (2 * m + 1 - 1) / 2 = m by omega]

/-- For all $d \ge 1$, $C_d > 0$. -/
theorem expFreimanConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < expFreimanConst d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [expFreimanConst_def]
  split_ifs with h1 h2
  · positivity
  · have hpow : (1 : ℝ) < (2 : ℝ) ^ ((k + 1) / 2 + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((k + 1 - 1) / 2) := one_le_pow₀ (by norm_num)
    linarith

private theorem two_pow_sub_one_le_even {m : ℕ} (hm : 3 ≤ m) :
    (2 : ℝ) ^ (m + 1) - 1 ≤ 2 * ((3 : ℝ) / 2) ^ (2 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hrhs : 2 * ((3 : ℝ) / 2) ^ (2 * (m + 1) - 1) =
        (9 / 4) * (2 * ((3 : ℝ) / 2) ^ (2 * m - 1)) := by
      rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]
      ring
    have hlhs : (2 : ℝ) ^ (m + 1 + 1) - 1 = 2 * ((2 : ℝ) ^ (m + 1) - 1) + 1 := by
      rw [pow_succ']
      ring
    linarith

private theorem three_mul_two_pow_le_odd {m : ℕ} (hm : 3 ≤ m) :
    3 * (2 : ℝ) ^ m - 3 / 2 ≤ 2 * ((3 : ℝ) / 2) ^ (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hrhs : 2 * ((3 : ℝ) / 2) ^ (2 * (m + 1)) =
        (9 / 4) * (2 * ((3 : ℝ) / 2) ^ (2 * m)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    have hlhs : 3 * (2 : ℝ) ^ (m + 1) - 3 / 2 = 2 * (3 * (2 : ℝ) ^ m - 3 / 2) + 3 / 2 := by
      rw [pow_succ']
      ring
    linarith

/-- For all $d \ge 1$, $C_d \le 2 (3/2)^{d - 1}$. -/
theorem expFreimanConst_le_two_mul_three_halves {d : ℕ} (hd : 1 ≤ d) :
    expFreimanConst d ≤ 2 * ((3 : ℝ) / 2) ^ (d - 1) := by
  by_cases hd5 : d ≤ 5
  · rw [expFreimanConst_of_le_five hd5]
  · rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, expFreimanConst_two_mul (by omega)]
      exact two_pow_sub_one_le_even (by omega)
    · rw [expFreimanConst_two_mul_add_one (by omega)]
      simpa using three_mul_two_pow_le_odd (by omega)

/-- For all $d \ge 1$, $C_d \le 2^d$. -/
theorem expFreimanConst_le_two_pow {d : ℕ} (hd : 1 ≤ d) :
    expFreimanConst d ≤ (2 : ℝ) ^ d := by
  calc expFreimanConst d ≤ 2 * ((3 : ℝ) / 2) ^ (d - 1) :=
        expFreimanConst_le_two_mul_three_halves hd
    _ ≤ 2 * (2 : ℝ) ^ (d - 1) := by
        gcongr
        norm_num
    _ = (2 : ℝ) ^ d := by
        conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']

/-! ### Parallelepipeds and Exponential Freiman Dimension -/

/-- A non-degenerate $d$-dimensional parallelepiped has $2^d$ distinct vertices. -/
theorem parallelepipedVertices_card {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {d : ℕ} (v₀ : E) {v : Fin d → E} (hli : LinearIndependent ℝ v) :
    (parallelepipedVertices v₀ v).card = 2 ^ d := by
  rw [parallelepipedVertices_def, Finset.card_image_of_injective]
  · simp [Finset.card_univ]
  · intro ε₁ ε₂ h
    have hsum : ∑ i, ((ε₁ i).val : ℝ) • v i = ∑ i, ((ε₂ i).val : ℝ) • v i :=
      add_left_cancel h
    have hcoeff := Fintype.linearIndependent_iffₛ.mp hli _ _ hsum
    ext i
    exact Nat.cast_injective (hcoeff i)

/-- Containing a non-degenerate $n$-dimensional parallelepiped implies containing a
non-degenerate $d$-dimensional parallelepiped for every $d \le n$. -/
theorem ContainsParallelepiped.of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Finset E} {n d : ℕ} (hdn : d ≤ n) (h : ContainsParallelepiped A n) :
    ContainsParallelepiped A d := by
  rw [containsParallelepiped_def] at h ⊢
  rcases h with ⟨v₀, v, hli, hmem⟩
  refine ⟨v₀, v ∘ Fin.castLE hdn, hli.comp (Fin.castLE hdn) (Fin.castLE_injective hdn), ?_⟩
  intro ε
  let ε' : Fin n → Fin 2 := fun j ↦ if hj : j.val < d then ε ⟨j.val, hj⟩ else 0
  have hsum : ∑ i : Fin d, ((ε i).val : ℝ) • (v ∘ Fin.castLE hdn) i =
      ∑ j : Fin n, ((ε' j).val : ℝ) • v j := by
    have himg : ∑ j ∈ Finset.univ.image (Fin.castLE hdn), ((ε' j).val : ℝ) • v j =
        ∑ i : Fin d, ((ε i).val : ℝ) • (v ∘ Fin.castLE hdn) i := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ Fin.castLE_injective hdn hxy)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : (Fin.castLE hdn i).val < d := i.isLt
      have hε : ε' (Fin.castLE hdn i) = ε i := by
        change (if hj : (Fin.castLE hdn i).val < d then ε ⟨_, hj⟩ else 0) = ε i
        split_ifs
        congr 1
      rw [hε]
      rfl
    rw [← himg]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnlt : ¬ j.val < d := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hε0 : ε' j = 0 := by
      change (if hj : j.val < d then ε ⟨j.val, hj⟩ else 0) = 0
      split_ifs
      rfl
    simp [hε0]
  rw [hsum]
  exact hmem ε'

/-- Containing a non-degenerate $d$-dimensional parallelepiped is preserved under linear
equivalences. -/
theorem ContainsParallelepiped.map_linearEquiv
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [DecidableEq F]
    (e : E ≃ₗ[ℝ] F) {A : Finset E} {d : ℕ} (h : ContainsParallelepiped A d) :
    ContainsParallelepiped (A.image e) d := by
  rw [containsParallelepiped_def] at h ⊢
  rcases h with ⟨v₀, v, hli, hmem⟩
  refine ⟨e v₀, e ∘ v, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : e (∑ j, g j • v j) = 0 := by
      simpa [map_sum, map_smul] using hg
    exact Fintype.linearIndependent_iff.mp hli g (e.map_eq_zero_iff.mp hg') i
  · intro ε
    rw [Finset.mem_image]
    refine ⟨v₀ + ∑ i, ((ε i).val : ℝ) • v i, hmem ε, ?_⟩
    simp [map_add, map_sum, map_smul]

/-- If $A$ contains a non-degenerate $d$-dimensional parallelepiped, then $|A| \ge 2^d$. -/
theorem two_pow_le_card_of_containsParallelepiped
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Finset E} {d : ℕ} (h : ContainsParallelepiped A d) :
    2 ^ d ≤ A.card := by
  classical
  rw [containsParallelepiped_iff_subset] at h
  rcases h with ⟨v₀, v, hli, hsub⟩
  calc 2 ^ d = (parallelepipedVertices v₀ v).card := (parallelepipedVertices_card v₀ hli).symm
    _ ≤ A.card := Finset.card_le_card hsub

private theorem containsParallelepiped_bddAbove
    {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Finset E) :
    BddAbove {k : ℕ | ContainsParallelepiped A k} := by
  refine ⟨A.card, fun k hk ↦ ?_⟩
  have hpow := two_pow_le_card_of_containsParallelepiped hk
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- If $A$ contains a non-degenerate $d$-dimensional parallelepiped, then
$d \le \dim_{\mathrm{EF}}(A)$. -/
theorem le_expFreimanDim_of_containsParallelepiped
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Finset E} {d : ℕ} (h : ContainsParallelepiped A d) :
    d ≤ expFreimanDim A := by
  rw [expFreimanDim_def]
  exact le_csSup (containsParallelepiped_bddAbove A) h

/-- For every $1 \le d \le \dim_{\mathrm{EF}}(A)$, $A$ contains a non-degenerate
$d$-dimensional parallelepiped. -/
theorem containsParallelepiped_of_le_expFreimanDim
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Finset E} {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ expFreimanDim A) :
    ContainsParallelepiped A d := by
  rw [expFreimanDim_def] at hd
  have hne : {k : ℕ | ContainsParallelepiped A k}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, csSup_empty] at hd
    change d ≤ 0 at hd
    omega
  have hmem : ContainsParallelepiped A (sSup {k : ℕ | ContainsParallelepiped A k}) :=
    Nat.sSup_mem hne (containsParallelepiped_bddAbove A)
  exact ContainsParallelepiped.of_le hd hmem

/-- For $d \ge 1$, $\dim_{\mathrm{EF}}(A) = d$ if and only if $A$ contains a non-degenerate
$d$-dimensional parallelepiped and no non-degenerate $k$-dimensional parallelepiped for
$k > d$. -/
theorem expFreimanDim_eq_iff
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Finset E} {d : ℕ} (hd : 1 ≤ d) :
    expFreimanDim A = d ↔
      ContainsParallelepiped A d ∧ ∀ k, d < k → ¬ ContainsParallelepiped A k := by
  constructor
  · intro hdim
    refine ⟨containsParallelepiped_of_le_expFreimanDim hd hdim.ge, fun k hdk hk ↦ ?_⟩
    have hk_le := le_expFreimanDim_of_containsParallelepiped hk
    omega
  · rintro ⟨hd_cont, hmax⟩
    refine le_antisymm ?_ (le_expFreimanDim_of_containsParallelepiped hd_cont)
    rw [expFreimanDim_def]
    refine csSup_le ⟨d, hd_cont⟩ fun k hk ↦ ?_
    by_contra! hdk
    exact hmax k hdk hk

/-- In a finite-dimensional real vector space $E$, $\dim_{\mathrm{EF}}(A) \le
\dim_{\mathbb{R}}(E)$. -/
theorem expFreimanDim_le_finrank
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (A : Finset E) : expFreimanDim A ≤ Module.finrank ℝ E := by
  rw [expFreimanDim_def]
  by_cases hne : {k : ℕ | ContainsParallelepiped A k}.Nonempty
  · refine csSup_le hne fun k hk ↦ ?_
    change ContainsParallelepiped A k at hk
    rw [containsParallelepiped_def] at hk
    rcases hk with ⟨_, v, hli, _⟩
    simpa using hli.fintype_card_le_finrank
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

end Papers.arxiv_2512_14403
