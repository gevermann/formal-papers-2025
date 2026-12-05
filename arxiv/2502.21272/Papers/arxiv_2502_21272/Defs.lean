module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "$B_h$-sets of real
   and complex numbers", arXiv:2502.21272 (v3), https://arxiv.org/abs/2502.21272 (DOI:
   https://doi.org/10.4153/S0008439525100775). Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon

/-!
# Integer Simplices, Sumset Representations, and $B_h$ / $B_h[g]$ Vectors

This module formalizes the foundational definitions and algebraic properties for $h$-fold sumsets,
the integer simplex $\mathcal{X}_{h,n}$, $B_h$-vectors, $B_h[g]$-vectors, and the infinite
intersection $\mathcal{B}_\infty$ over additive commutative monoids and semirings, together with
concrete positive and negative witnesses in $\mathbb{R}^3$ and $\mathbb{C}^3$.

## Main declarations

* `Set.nsmul_eq_setOf_sum`, `Set.nsmul_range_eq_image_natSimplex`, `sum_nsmul_eq_dotProduct`:
  pointwise $h$-fold sumsets as $h$-tuple sums and as integer-simplex linear combinations / dot
  products.
* `Finset.natSimplex`, `Finset.natSimplex_def`, `Finset.mem_natSimplex_iff`,
  `Finset.coe_natSimplex`, `Set.natSimplex`, `Set.natSimplex_def`, `Set.mem_natSimplex_iff`,
  `Set.finite_natSimplex`: the integer simplex
  $\mathcal{X}_{h,n} = \{x \in \mathbb{N}^n : \sum_i x_i = h\}$.
* `Set.le_of_mem_natSimplex`, `Set.abs_sub_le_of_mem_natSimplex`,
  `Set.norm_sub_le_of_mem_natSimplex`, `Set.norm_sub_eq_sup'_abs_sub`,
  `Set.sup'_abs_sub_le_of_mem_natSimplex`, `Set.sum_abs_sub_le_two_mul_of_mem_natSimplex`:
  $\ell^\infty$ and $\ell^1$ difference bounds on $\mathcal{X}_{h,n}$.
* `IsBhVector`, `bhVectorSet`, `bhInfVectorSet`, `IsBhgVector`, `bhgVectorSet`:
  $B_h$-vectors, $B_h[g]$-vectors, and $\mathcal{B}_\infty = \bigcap_{h \ge 1} \mathcal{B}_h$.
* `natSimplexEquivSym`, `isBhgVector_iff_forall_powersetCard`, `isBhgVector_iff_card_filter_le`,
  `isBhVector_iff_injOn_natSimplex`: bijection between $\mathcal{X}_{h,n}$ and $h$-multisets in
  `Set.range a`, fiber multiplicity characterizations, and simplex injectivity characterization.
* `IsBhgVector.comp_equiv`, `isBhgVector_comp_equiv_iff`, `IsBhVector.comp_equiv`,
  `isBhVector_comp_equiv_iff`, `mem_bhVectorSet_comp_perm_iff`, `IsBhgVector.mono_bound`,
  `bhgVectorSet_subset_bhgVectorSet`, `IsBhVector.isBhgVector`, `bhVectorSet_subset_bhgVectorSet`,
  `IsBhVector.of_succ`, `bhVectorSet_succ_subset`, `bhVectorSet_subset_zero`,
  `bhgVectorSet_zero_eq_empty`, `isBhgVector_smul_iff`, `isBhVector_smul_iff`:
  permutation invariance, parameter monotonicities, emptiness sharpness, and nonzero scalar
  dilation invariance.
* `baseBhVector`, `isBhVector_baseBhVector`, `baseBhVector_mem_bhVectorSet`,
  `complex_witness_mem_bhInfVectorSet`, `real_ap_notMem_bhVectorSet`,
  `complex_ap_notMem_bhVectorSet`, `real_ap_mem_bhgVectorSet`: explicit $(h+2)$-adic construction
  in characteristic zero and concrete benchmarks in $\mathbb{R}^3$ and $\mathbb{C}^3$.

## Source correspondence

* `main.tex`, Section 1 (sumsets and integer simplex):
  `Set.nsmul_eq_setOf_sum`, `Finset.natSimplex`, `Set.natSimplex`,
  `Set.nsmul_range_eq_image_natSimplex`, `sum_nsmul_eq_dotProduct`.
* `main.tex`, Section 1, Eq. (1) ($\ell^\infty$ and $\ell^1$ simplex bounds):
  `Set.le_of_mem_natSimplex`, `Set.abs_sub_le_of_mem_natSimplex`,
  `Set.norm_sub_le_of_mem_natSimplex`, `Set.norm_sub_eq_sup'_abs_sub`,
  `Set.sup'_abs_sub_le_of_mem_natSimplex`, `Set.sum_abs_sub_le_two_mul_of_mem_natSimplex`.
* `main.tex`, Section 1 ($B_h$-vectors and permutations),
  Section 2 (scalar dilations and $\mathcal{B}_\infty$), and Section 3 ($B_h[g]$-vectors):
  `IsBhVector`, `bhVectorSet`, `bhInfVectorSet`, `IsBhgVector`, `bhgVectorSet`,
  `isBhVector_iff_injOn_natSimplex`, `isBhVector_comp_equiv_iff`, `mem_bhVectorSet_comp_perm_iff`,
  `isBhVector_smul_iff`, `IsBhgVector.mono_bound`, `IsBhVector.isBhgVector`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2502_21272

/-! ### $h$-fold Sumsets and the Integer Simplex $\mathcal{X}_{h,n}$ -/

namespace Finset

/-- The finite integer simplex $\mathcal{X}_{h,n} = \{x \in \mathbb{N}^n : \sum_i x_i = h\}$. -/
def natSimplex (h n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (h + 1)).filter fun x ↦ ∑ i, x i = h

/-- Definitional unfolding of `Finset.natSimplex`. -/
theorem natSimplex_def (h n : ℕ) :
    natSimplex h n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (h + 1)).filter fun x ↦ ∑ i, x i = h :=
  rfl

/-- A tuple `x : Fin n → ℕ` belongs to `Finset.natSimplex h n` if and only if its coordinates sum
to `h`. -/
@[simp, grind =]
theorem mem_natSimplex_iff {h n : ℕ} {x : Fin n → ℕ} :
    x ∈ natSimplex h n ↔ ∑ i, x i = h := by
  rw [natSimplex_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, hx⟩⟩
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j)) (Finset.mem_univ i)
  omega

end Finset

namespace Set

/-- The integer simplex $\mathcal{X}_{h,n} = \{x \in \mathbb{N}^n : \sum_i x_i = h\}$ as a set. -/
def natSimplex (h n : ℕ) : Set (Fin n → ℕ) := {x : Fin n → ℕ | ∑ i, x i = h}

/-- Definitional unfolding of `Set.natSimplex`. -/
theorem natSimplex_def (h n : ℕ) : natSimplex h n = {x : Fin n → ℕ | ∑ i, x i = h} := rfl

/-- Membership in `Set.natSimplex h n` holds if and only if the coordinate sum equals `h`. -/
@[simp, grind =]
theorem mem_natSimplex_iff {h n : ℕ} {x : Fin n → ℕ} :
    x ∈ natSimplex h n ↔ ∑ i, x i = h := Iff.rfl

end Set

namespace Finset

/-- Coercing `Finset.natSimplex h n` to a `Set` yields `Set.natSimplex h n`. -/
@[simp]
theorem coe_natSimplex (h n : ℕ) :
    (Finset.natSimplex h n : Set (Fin n → ℕ)) = Set.natSimplex h n := by ext x; simp

end Finset

namespace Set

/-- The integer simplex `Set.natSimplex h n` is finite for all `h, n : ℕ`. -/
theorem finite_natSimplex (h n : ℕ) : (Set.natSimplex h n).Finite :=
  Finset.coe_natSimplex h n ▸ Finset.finite_toSet _

/-- Every coordinate of a vector in `Set.natSimplex h n` is at most `h`. -/
theorem le_of_mem_natSimplex {h n : ℕ} {x : Fin n → ℕ} (hx : x ∈ Set.natSimplex h n)
    (i : Fin n) : x i ≤ h :=
  (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j)) (Finset.mem_univ i)).trans_eq
    (mem_natSimplex_iff.mp hx)

/-- Coordinatewise integer difference bound `|x_i - y_i| ≤ h` on `Set.natSimplex h n`. -/
theorem abs_sub_le_of_mem_natSimplex {h n : ℕ} {x y : Fin n → ℕ}
    (hx : x ∈ Set.natSimplex h n) (hy : y ∈ Set.natSimplex h n) (i : Fin n) :
    |(x i : ℤ) - (y i : ℤ)| ≤ (h : ℤ) := by
  have hxi : x i ≤ h := le_of_mem_natSimplex hx i
  have hyi : y i ≤ h := le_of_mem_natSimplex hy i
  rw [abs_le]
  omega

/-- Sup-norm bound `‖x - y‖ ≤ h` in `Fin n → ℝ` for `x, y ∈ Set.natSimplex h n`. -/
theorem norm_sub_le_of_mem_natSimplex {h n : ℕ} {x y : Fin n → ℕ}
    (hx : x ∈ Set.natSimplex h n) (hy : y ∈ Set.natSimplex h n) :
    ‖(fun i : Fin n ↦ (x i : ℝ)) - (fun i : Fin n ↦ (y i : ℝ))‖ ≤ (h : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg h)]
  intro i
  change |(x i : ℝ) - (y i : ℝ)| ≤ (h : ℝ)
  exact_mod_cast abs_sub_le_of_mem_natSimplex hx hy i

/-- For `0 < n`, the sup-norm of the real difference of `x, y : Fin n → ℕ` equals the maximum
coordinatewise absolute difference `max_i |x_i - y_i|`. -/
theorem norm_sub_eq_sup'_abs_sub {n : ℕ} (hn : 0 < n) (x y : Fin n → ℕ) :
    ‖(fun i : Fin n ↦ (x i : ℝ)) - (fun i : Fin n ↦ (y i : ℝ))‖ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ |(x i : ℝ) - (y i : ℝ)| := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  let f : Fin n → ℝ := (fun i ↦ (x i : ℝ)) - fun i ↦ (y i : ℝ)
  refine le_antisymm ?_ ?_
  · have hnonneg : 0 ≤ Finset.univ.sup' hne fun i ↦ |(x i : ℝ) - (y i : ℝ)| :=
      (abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |(x i : ℝ) - (y i : ℝ)|) (Finset.mem_univ ⟨0, hn⟩))
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
    change |(x i : ℝ) - (y i : ℝ)| ≤ _
    exact Finset.le_sup' (fun j ↦ |(x j : ℝ) - (y j : ℝ)|) (Finset.mem_univ i)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hi : ‖f i‖ ≤ ‖f‖ := norm_le_pi_norm f i
    simpa [f] using hi

/-- For `0 < n` and `x, y ∈ Set.natSimplex h n`, the maximum coordinatewise absolute difference
`max_i |x_i - y_i|` is at most `h`. -/
theorem sup'_abs_sub_le_of_mem_natSimplex {h n : ℕ} (hn : 0 < n) {x y : Fin n → ℕ}
    (hx : x ∈ Set.natSimplex h n) (hy : y ∈ Set.natSimplex h n) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ |(x i : ℝ) - (y i : ℝ)|) ≤ (h : ℝ) := by
  rw [← norm_sub_eq_sup'_abs_sub hn x y]
  exact norm_sub_le_of_mem_natSimplex hx hy

/-- $\ell^1$ difference bound `∑ i, |x_i - y_i| ≤ 2 * h` for `x, y ∈ Set.natSimplex h n`. -/
theorem sum_abs_sub_le_two_mul_of_mem_natSimplex {h n : ℕ} {x y : Fin n → ℕ}
    (hx : x ∈ Set.natSimplex h n) (hy : y ∈ Set.natSimplex h n) :
    ∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ≤ 2 * (h : ℝ) := by
  have hle : ∀ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ≤ (x i : ℝ) + (y i : ℝ) := fun i ↦ by
    refine (abs_sub (x i : ℝ) (y i : ℝ)).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg (x i)), abs_of_nonneg (Nat.cast_nonneg (y i))]
  calc
    ∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)|
        ≤ ∑ i : Fin n, ((x i : ℝ) + (y i : ℝ)) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = (∑ i : Fin n, (x i : ℝ)) + ∑ i : Fin n, (y i : ℝ) := Finset.sum_add_distrib
    _ = ((∑ i : Fin n, x i : ℕ) : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) := by simp
    _ = 2 * (h : ℝ) := by
      rw [mem_natSimplex_iff.mp hx, mem_natSimplex_iff.mp hy]
      ring

/-- The pointwise $h$-fold sumset `h • A` in an additive commutative monoid equals the set of sums
of $h$-tuples of elements of `A`. -/
theorem nsmul_eq_setOf_sum {G : Type*} [AddCommMonoid G] (h : ℕ) (A : Set G) :
    h • A = {w : G | ∃ a' : Fin h → G, (∀ i, a' i ∈ A) ∧ ∑ i, a' i = w} := by
  induction h with
  | zero =>
    ext w
    simp [eq_comm]
  | succ h ih =>
    ext w
    rw [succ_nsmul, ih, Set.mem_add]
    constructor
    · rintro ⟨u, ⟨a', ha', rfl⟩, v, hv, rfl⟩
      refine ⟨Fin.snoc a' v, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hv
        · simpa using ha' j
      · simp [Fin.sum_univ_castSucc]
    · rintro ⟨a', ha', rfl⟩
      refine ⟨∑ j : Fin h, a' (Fin.castSucc j), ⟨fun j ↦ a' (Fin.castSucc j),
        fun j ↦ ha' (Fin.castSucc j), rfl⟩, a' (Fin.last h), ha' (Fin.last h), ?_⟩
      rw [← Fin.sum_univ_castSucc]

private lemma sum_nsmul_mem_nsmul_range {G : Type*} [AddCommMonoid G] {n : ℕ}
    (a : Fin n → G) : ∀ {h : ℕ} (x : Fin n → ℕ), ∑ i, x i = h →
      (∑ i, x i • a i) ∈ h • Set.range a
  | 0, x, hx => by
    have hx0 : ∀ i, x i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hx)
    simp [hx0]
  | h + 1, x, hx => by
    classical
    have hne : ∑ i, x i ≠ 0 := by omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let x' : Fin n → ℕ := Function.update x i₀ (x i₀ - 1)
    have hx'_sum : ∑ i, x' i = h := by
      have hsplit : x i₀ + ∑ i ∈ Finset.univ.erase i₀, x i = h + 1 := by
        rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hsplit' : x' i₀ + ∑ i ∈ Finset.univ.erase i₀, x' i = ∑ i, x' i :=
        Finset.add_sum_erase _ _ (Finset.mem_univ i₀)
      have herase : ∑ i ∈ Finset.univ.erase i₀, x' i = ∑ i ∈ Finset.univ.erase i₀, x i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ x
      have hi₀' : x' i₀ = x i₀ - 1 := Function.update_self i₀ (x i₀ - 1) x
      omega
    have hsum_eq : ∑ i, x i • a i = (∑ i, x' i • a i) + a i₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ (fun i ↦ x' i • a i) (Finset.mem_univ i₀)]
      have herase : ∑ i ∈ Finset.univ.erase i₀, x' i • a i =
          ∑ i ∈ Finset.univ.erase i₀, x i • a i :=
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [x']
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hhead : x i₀ • a i₀ = x' i₀ • a i₀ + a i₀ := by
        have hk : x i₀ = (x i₀ - 1) + 1 := by omega
        simp only [x', Function.update_self]
        nth_rw 1 [hk]
        rw [succ_nsmul]
      rw [herase, hhead]
      abel
    rw [hsum_eq, succ_nsmul]
    exact Set.add_mem_add (sum_nsmul_mem_nsmul_range a x' hx'_sum) ⟨i₀, rfl⟩

/-- The $h$-fold sumset of `Set.range a` equals the image of `Set.natSimplex h n` under the
$\mathbb{N}$-linear combination map `x ↦ ∑ i, x i • a i`. -/
theorem nsmul_range_eq_image_natSimplex {G : Type*} [AddCommMonoid G] (h n : ℕ)
    (a : Fin n → G) :
    h • Set.range a = (fun x : Fin n → ℕ ↦ ∑ i, x i • a i) '' Set.natSimplex h n := by
  classical
  ext w
  constructor
  · intro hw
    rw [nsmul_eq_setOf_sum] at hw
    rcases hw with ⟨a', ha', rfl⟩
    choose f hf using ha'
    refine ⟨fun i ↦ (Finset.univ.filter fun j : Fin h ↦ f j = i).card, ?_, ?_⟩
    · rw [mem_natSimplex_iff]
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := f) (s := Finset.univ) (t := Finset.univ) (fun j _ ↦ Finset.mem_univ (f j))).symm
    · calc
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin h ↦ f j = i).card • a i
            = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ f j = i), a i := by
              simp [Finset.sum_const]
        _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ f j = i), a' j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
                rw [← hf j, (Finset.mem_filter.mp hj).2]
        _ = ∑ j : Fin h, a' j :=
              Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (f j)) a'
  · rintro ⟨x, hx, rfl⟩
    exact sum_nsmul_mem_nsmul_range a x (mem_natSimplex_iff.mp hx)

end Set

/-- Over a semiring `R`, the $\mathbb{N}$-linear combination `∑ i, x i • a i` coincides with the
dot product `(fun i ↦ (x i : R)) ⬝ᵥ a`. -/
theorem sum_nsmul_eq_dotProduct {R : Type*} [Semiring R] {n : ℕ} (x : Fin n → ℕ)
    (a : Fin n → R) :
    (∑ i : Fin n, x i • a i) = (fun i ↦ (x i : R)) ⬝ᵥ a := by
  simp [dotProduct, nsmul_eq_mul]

/-! ### $B_h$-Vectors, $\mathcal{B}_h$, $\mathcal{B}_\infty$, and $B_h[g]$-Vectors -/

private lemma injective_iff_ncard_range_eq {α : Type*} {n : ℕ} {a : Fin n → α} :
    Function.Injective a ↔ (Set.range a).ncard = n := by
  classical
  refine ⟨fun ha ↦ by simpa using Set.ncard_range_of_injective ha, fun hcard ↦ ?_⟩
  have himg : Set.range a = ((Finset.univ.image a : Finset α) : Set α) := by simp
  rw [himg, Set.ncard_coe_finset] at hcard
  have hinj : Set.InjOn a ↑(Finset.univ : Finset (Fin n)) :=
    Finset.card_image_iff.mp (hcard.trans (Finset.card_fin n).symm)
  exact fun i j hij ↦
    hinj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij

section ImplicitPredicates

variable {G : Type*} [AddCommMonoid G]

/-- A vector `a : Fin n → G` is a $B_h$-vector if its coordinates are pairwise distinct and its
coordinate set `Set.range a` is an additive $B_h[1]$ set. -/
def IsBhVector {n : ℕ} (h : ℕ) (a : Fin n → G) : Prop :=
  Function.Injective a ∧ Set.IsAddSidonOfOrder (Set.range a) h 1

/-- Definitional unfolding of `IsBhVector`. -/
theorem isBhVector_def {n : ℕ} (h : ℕ) (a : Fin n → G) :
    IsBhVector h a = (Function.Injective a ∧ Set.IsAddSidonOfOrder (Set.range a) h 1) :=
  rfl

/-- Logical characterization of `IsBhVector`. -/
@[simp, grind =]
theorem isBhVector_iff {n h : ℕ} {a : Fin n → G} :
    IsBhVector h a ↔ Function.Injective a ∧ Set.IsAddSidonOfOrder (Set.range a) h 1 :=
  Iff.rfl

/-- Characterization of `IsBhVector h a` via `(Set.range a).ncard = n`. -/
theorem isBhVector_iff_ncard_eq {n h : ℕ} {a : Fin n → G} :
    IsBhVector h a ↔ (Set.range a).ncard = n ∧ Set.IsAddSidonOfOrder (Set.range a) h 1 := by
  rw [isBhVector_iff, injective_iff_ncard_range_eq]

/-- At order `h = 2`, `a` is a $B_2$-vector if and only if `a` is injective and `Set.range a` is an
additive Sidon set. -/
theorem isBhVector_two_iff_isAddSidon {n : ℕ} {a : Fin n → G} :
    IsBhVector 2 a ↔ Function.Injective a ∧ Set.IsAddSidon (Set.range a) := by
  rw [isBhVector_iff, Set.isAddSidonOfOrder_two_one_iff_isAddSidon]

/-- Every $B_h$-vector has pairwise distinct coordinates. -/
theorem IsBhVector.injective {n h : ℕ} {a : Fin n → G} (ha : IsBhVector h a) :
    Function.Injective a :=
  ha.1

/-- A vector `a : Fin n → G` is a $B_h[g]$-vector if its coordinates are pairwise distinct and its
coordinate set `Set.range a` is an additive $B_h[g]$ set. -/
def IsBhgVector {n : ℕ} (h g : ℕ) (a : Fin n → G) : Prop :=
  Function.Injective a ∧ Set.IsAddSidonOfOrder (Set.range a) h g

/-- Definitional unfolding of `IsBhgVector`. -/
theorem isBhgVector_def {n : ℕ} (h g : ℕ) (a : Fin n → G) :
    IsBhgVector h g a = (Function.Injective a ∧ Set.IsAddSidonOfOrder (Set.range a) h g) :=
  rfl

/-- Logical characterization of `IsBhgVector`. -/
@[simp, grind =]
theorem isBhgVector_iff {n h g : ℕ} {a : Fin n → G} :
    IsBhgVector h g a ↔ Function.Injective a ∧ Set.IsAddSidonOfOrder (Set.range a) h g :=
  Iff.rfl

/-- Characterization of `IsBhgVector h g a` via `(Set.range a).ncard = n`. -/
theorem isBhgVector_iff_ncard_eq {n h g : ℕ} {a : Fin n → G} :
    IsBhgVector h g a ↔ (Set.range a).ncard = n ∧ Set.IsAddSidonOfOrder (Set.range a) h g := by
  rw [isBhgVector_iff, injective_iff_ncard_range_eq]

/-- Every $B_h[g]$-vector has pairwise distinct coordinates. -/
theorem IsBhgVector.injective {n h g : ℕ} {a : Fin n → G} (ha : IsBhgVector h g a) :
    Function.Injective a :=
  ha.1

/-- A $B_h[1]$-vector is equivalently a $B_h$-vector. -/
@[simp high]
theorem isBhgVector_one_iff {n h : ℕ} {a : Fin n → G} :
    IsBhgVector h 1 a ↔ IsBhVector h a :=
  Iff.rfl

/-- A $B_2[1]$-vector is equivalently an injective vector whose range is an additive Sidon set. -/
theorem isBhgVector_two_one_iff_isAddSidon {n : ℕ} {a : Fin n → G} :
    IsBhgVector 2 1 a ↔ Function.Injective a ∧ Set.IsAddSidon (Set.range a) := by
  rw [isBhgVector_iff, Set.isAddSidonOfOrder_two_one_iff_isAddSidon]

end ImplicitPredicates

section ExplicitSets

variable (G : Type*) [AddCommMonoid G]

/-- The set $\mathcal{B}_h$ of all $B_h$-vectors in `Fin n → G`. -/
def bhVectorSet (n h : ℕ) : Set (Fin n → G) := {a | IsBhVector h a}

/-- Definitional unfolding of `bhVectorSet`. -/
theorem bhVectorSet_def (n h : ℕ) : bhVectorSet G n h = {a | IsBhVector h a} := rfl

/-- The intersection $\mathcal{B}_\infty = \bigcap_{h \ge 1} \mathcal{B}_h$ of $B_h$-vector sets
across all positive orders `h`. -/
def bhInfVectorSet (n : ℕ) : Set (Fin n → G) := ⋂ (h : ℕ) (_ : 1 ≤ h), bhVectorSet G n h

/-- Definitional unfolding of `bhInfVectorSet`. -/
theorem bhInfVectorSet_def (n : ℕ) :
    bhInfVectorSet G n = ⋂ (h : ℕ) (_ : 1 ≤ h), bhVectorSet G n h := rfl

/-- The set of all $B_h[g]$-vectors in `Fin n → G`. -/
def bhgVectorSet (n h g : ℕ) : Set (Fin n → G) := {a | IsBhgVector h g a}

/-- Definitional unfolding of `bhgVectorSet`. -/
theorem bhgVectorSet_def (n h g : ℕ) : bhgVectorSet G n h g = {a | IsBhgVector h g a} := rfl

/-- At multiplicity bound `g = 1`, `bhgVectorSet` coincides with `bhVectorSet`. -/
@[simp]
theorem bhgVectorSet_one (n h : ℕ) : bhgVectorSet G n h 1 = bhVectorSet G n h := rfl

end ExplicitSets

section SetMembership

variable {G : Type*} [AddCommMonoid G]

/-- Membership in `bhVectorSet G n h` is equivalent to `IsBhVector h a`. -/
@[simp, grind =]
theorem mem_bhVectorSet_iff {n h : ℕ} {a : Fin n → G} :
    a ∈ bhVectorSet G n h ↔ IsBhVector h a := Iff.rfl

/-- Membership in `bhInfVectorSet G n` holds if and only if `a` is a $B_h$-vector for all
`1 ≤ h`. -/
@[simp, grind =]
theorem mem_bhInfVectorSet_iff {n : ℕ} {a : Fin n → G} :
    a ∈ bhInfVectorSet G n ↔ ∀ h, 1 ≤ h → IsBhVector h a := by simp [bhInfVectorSet_def]

/-- Membership in `bhgVectorSet G n h g` is equivalent to `IsBhgVector h g a`. -/
@[simp, grind =]
theorem mem_bhgVectorSet_iff {n h g : ℕ} {a : Fin n → G} :
    a ∈ bhgVectorSet G n h g ↔ IsBhgVector h g a := Iff.rfl

end SetMembership

/-! ### Degenerate Orders, Simplex Bijection, Fiber Bounds, and Symmetries -/

section DegenerateExplicit

variable {G : Type*} [AddCommMonoid G]

/-- At order `h = 0`, `a` is a $B_0$-vector if and only if `a` is injective. -/
theorem isBhVector_zero_iff {n : ℕ} {a : Fin n → G} :
    IsBhVector 0 a ↔ Function.Injective a := by
  rw [isBhVector_iff, and_iff_left (Set.isAddSidonOfOrder_zero (le_refl 1))]

/-- At order `h = 1`, `a` is a $B_1$-vector if and only if `a` is injective. -/
theorem isBhVector_one_iff {n : ℕ} {a : Fin n → G} :
    IsBhVector 1 a ↔ Function.Injective a := by
  rw [isBhVector_iff, and_iff_left (Set.isAddSidonOfOrder_one (le_refl 1))]

end DegenerateExplicit

section DegenerateSets

variable (G : Type*) [AddCommMonoid G]

/-- At order `h = 0`, `bhVectorSet G n 0` is the set of injective vectors in `Fin n → G`. -/
theorem bhVectorSet_zero_eq (n : ℕ) :
    bhVectorSet G n 0 = {a : Fin n → G | Function.Injective a} := by ext; exact isBhVector_zero_iff

/-- At order `h = 1`, `bhVectorSet G n 1` is the set of injective vectors in `Fin n → G`. -/
theorem bhVectorSet_one_eq (n : ℕ) :
    bhVectorSet G n 1 = {a : Fin n → G | Function.Injective a} := by ext; exact isBhVector_one_iff

/-- Every $B_h$-vector belongs to `bhVectorSet G n 0`. -/
theorem bhVectorSet_subset_zero (n h : ℕ) :
    bhVectorSet G n h ⊆ bhVectorSet G n 0 := fun _ ha ↦ isBhVector_zero_iff.mpr ha.injective

end DegenerateSets

section SimplexBijection

private lemma multiset_sum_finset_sum {ι α : Type*} [AddCommMonoid α] (s : Finset ι)
    (f : ι → Multiset α) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Multiset.sum_add, ih, Finset.sum_insert hi]

private lemma multiset_count_finset_sum {ι α : Type*} [DecidableEq α] (z : α) (s : Finset ι)
    (f : ι → Multiset α) :
    Multiset.count z (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.count z (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Multiset.count_add, ih, Finset.sum_insert hi]

private lemma replicate_count_sum_eq {α : Type*} [DecidableEq α] {n h : ℕ} {a : Fin n → α}
    (ha : Function.Injective a) (m : {m : Sym α h // ∀ z ∈ m, z ∈ Set.range a}) :
    ∑ i : Fin n, Multiset.replicate (Multiset.count (a i) (m.1 : Multiset α)) (a i) =
      (m.1 : Multiset α) := by
  ext z
  rw [multiset_count_finset_sum]
  by_cases hz : z ∈ Set.range a
  · rcases hz with ⟨i₀, rfl⟩
    simp [Multiset.count_replicate, ha.eq_iff]
  · have hne : ∀ i : Fin n, a i ≠ z := fun i heq ↦ hz ⟨i, heq⟩
    have hnotmem : z ∉ (m.1 : Multiset α) := fun hzm ↦ hz (m.2 z hzm)
    rw [Multiset.count_eq_zero_of_notMem hnotmem]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [Multiset.count_replicate, hne i]

/-- For an injective tuple `a : Fin n → α`, the multiset map sending `x ∈ Finset.natSimplex h n`
to `∑ i, Multiset.replicate (x i) (a i)` is a bijection onto the $h$-element multisets supported
in `Set.range a`. -/
noncomputable def natSimplexEquivSym {α : Type*} {n h : ℕ} {a : Fin n → α}
    (ha : Function.Injective a) :
    {x // x ∈ Finset.natSimplex h n} ≃ {m : Sym α h // ∀ z ∈ m, z ∈ Set.range a} where
  toFun x :=
    ⟨⟨∑ i : Fin n, Multiset.replicate (x.1 i) (a i), by
        rw [Multiset.card_sum]
        simpa [Multiset.card_replicate] using Finset.mem_natSimplex_iff.mp x.2⟩,
      fun z hz ↦ by
        have hz' : z ∈ ∑ i : Fin n, Multiset.replicate (x.1 i) (a i) := hz
        rcases Multiset.mem_sum.mp hz' with ⟨i, _, hzi⟩
        exact ⟨i, (Multiset.eq_of_mem_replicate hzi).symm⟩⟩
  invFun m :=
    ⟨fun i ↦ @Multiset.count α (Classical.decEq α) (a i) (m.1 : Multiset α), by
      classical
      have hcard := congrArg Multiset.card (replicate_count_sum_eq ha m)
      rw [Multiset.card_sum] at hcard
      have hcard' : (∑ i : Fin n, Multiset.count (a i) (m.1 : Multiset α)) = h := by
        simpa [Multiset.card_replicate] using hcard
      exact Finset.mem_natSimplex_iff.mpr (by convert hcard')⟩
  left_inv x := by
    classical
    ext i
    change @Multiset.count α (Classical.decEq α) (a i)
        (∑ j : Fin n, Multiset.replicate (x.1 j) (a j)) = x.1 i
    have hcnt :
        Multiset.count (a i) (∑ j : Fin n, Multiset.replicate (x.1 j) (a j)) = x.1 i := by
      rw [multiset_count_finset_sum]
      simp [Multiset.count_replicate, ha.eq_iff]
    convert hcnt
  right_inv m := by
    classical
    ext1
    apply Sym.ext_iff.mpr
    change (∑ i : Fin n,
        Multiset.replicate (@Multiset.count α (Classical.decEq α) (a i) (m.1 : Multiset α))
          (a i)) = (m.1 : Multiset α)
    convert replicate_count_sum_eq ha m

/-- Underlying multiset of `natSimplexEquivSym ha x`. -/
@[simp]
theorem coe_natSimplexEquivSym_apply {α : Type*} {n h : ℕ} {a : Fin n → α}
    (ha : Function.Injective a) (x : {x // x ∈ Finset.natSimplex h n}) :
    ((natSimplexEquivSym ha x : Sym α h) : Multiset α) =
      ∑ i : Fin n, Multiset.replicate (x.1 i) (a i) :=
  rfl

/-- Evaluation of `(natSimplexEquivSym ha).symm` via `Multiset.count`. -/
@[simp]
theorem natSimplexEquivSym_symm_apply {α : Type*} [DecidableEq α] {n h : ℕ} {a : Fin n → α}
    (ha : Function.Injective a) (m : {m : Sym α h // ∀ z ∈ m, z ∈ Set.range a}) (i : Fin n) :
    ((natSimplexEquivSym ha).symm m).1 i = Multiset.count (a i) (m.1 : Multiset α) := by
  change @Multiset.count α (Classical.decEq α) (a i) (m.1 : Multiset α) =
    Multiset.count (a i) (m.1 : Multiset α)
  congr!

end SimplexBijection

section SymmetriesAndCharacterizations

variable {G : Type*} [AddCommMonoid G]

/-- Decidable-equality-free characterization of `IsBhgVector h g a`: `a` is injective and no
`(g + 1)`-element subset of `Finset.natSimplex h n` consists of vectors with identical sums
`∑ i, x i • a i`. -/
theorem isBhgVector_iff_forall_powersetCard {n h g : ℕ} {a : Fin n → G} :
    IsBhgVector h g a ↔
      Function.Injective a ∧
        ∀ S ∈ (Finset.natSimplex h n).powersetCard (g + 1),
          ¬ ∀ x ∈ S, ∀ y ∈ S, ∑ i, x i • a i = ∑ i, y i • a i := by
  classical
  rw [isBhgVector_iff, Set.isAddSidonOfOrder_iff]
  refine and_congr_right fun ha ↦ ?_
  let e := natSimplexEquivSym ha (h := h)
  constructor
  · intro hSidon S hS hEq
    rw [Finset.mem_powersetCard] at hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hSne
    let f : {x // x ∈ S} → Sym G h := fun x ↦ (e ⟨x.1, hS.1 x.2⟩).1
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      have heq := e.injective (Subtype.ext hxy)
      injection heq with hval
      exact Subtype.ext hval
    let F : Finset (Sym G h) := S.attach.image f
    have hF_card : F.card = g + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, hS.2]
    have hF_le : F.card ≤ g := hSidon (∑ i, x₀ i • a i) F fun m hm ↦ by
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hm
      refine ⟨(e ⟨x, hS.1 hx⟩).2, ?_⟩
      change ((e ⟨x, hS.1 hx⟩ : Sym G h) : Multiset G).sum = ∑ i, x₀ i • a i
      rw [coe_natSimplexEquivSym_apply, multiset_sum_finset_sum]
      simpa [Multiset.sum_replicate] using hEq x hx x₀ hx₀
    omega
  · intro hPow w F hF
    let f : {m // m ∈ F} → Fin n → ℕ := fun m ↦ (e.symm ⟨m.1, (hF m.1 m.2).1⟩).1
    have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦ by
      have heq := e.symm.injective (Subtype.ext hm)
      injection heq with hval
      exact Subtype.ext hval
    let T : Finset (Fin n → ℕ) := F.attach.image f
    have hT_sub : T ⊆ Finset.natSimplex h n := fun x hx ↦ by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e.symm ⟨m.1, (hF m.1 m.2).1⟩).2
    have hT_sum : ∀ x ∈ T, ∑ i, x i • a i = w := fun x hx ↦ by
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hx
      have hm_eq : (e (e.symm ⟨m, (hF m hm).1⟩)).1 = m := by simp
      have hmsum : (((e (e.symm ⟨m, (hF m hm).1⟩)).1 : Sym G h) : Multiset G).sum = w := by
        rw [hm_eq]
        exact (hF m hm).2
      rw [coe_natSimplexEquivSym_apply, multiset_sum_finset_sum] at hmsum
      simpa [f, Multiset.sum_replicate] using hmsum
    have hT_card : T.card = F.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
    by_contra hgt
    have hle : g + 1 ≤ T.card := by omega
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hle
    exact hPow S (Finset.mem_powersetCard.mpr ⟨hST.trans hT_sub, hScard⟩) fun x hx y hy ↦
      (hT_sum x (hST hx)).trans (hT_sum y (hST hy)).symm

/-- Fiber-cardinality characterization of `IsBhgVector h g a` over `[DecidableEq G]`: `a` is
injective and every fiber of `x ↦ ∑ i, x i • a i` on `Finset.natSimplex h n` has size at most
`g`. -/
theorem isBhgVector_iff_card_filter_le [DecidableEq G] {n h g : ℕ} {a : Fin n → G} :
    IsBhgVector h g a ↔
      Function.Injective a ∧
        ∀ w : G, ((Finset.natSimplex h n).filter fun x ↦ ∑ i, x i • a i = w).card ≤ g := by
  rw [isBhgVector_iff_forall_powersetCard]
  refine and_congr_right fun _ ↦ ⟨fun hPow w ↦ ?_, fun hCard S hS hEq ↦ ?_⟩
  · by_contra hgt
    have hle : g + 1 ≤ ((Finset.natSimplex h n).filter fun x ↦ ∑ i, x i • a i = w).card := by
      omega
    obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq hle
    have hS_sub : S ⊆ Finset.natSimplex h n :=
      hSF.trans (Finset.filter_subset _ _)
    exact hPow S (Finset.mem_powersetCard.mpr ⟨hS_sub, hScard⟩) fun x hx y hy ↦
      (Finset.mem_filter.mp (hSF hx)).2.trans (Finset.mem_filter.mp (hSF hy)).2.symm
  · rw [Finset.mem_powersetCard] at hS
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsub : S ⊆ (Finset.natSimplex h n).filter (fun x ↦ ∑ i, x i • a i = ∑ i, x₀ i • a i) :=
      fun x hx ↦ Finset.mem_filter.mpr ⟨hS.1 hx, hEq x hx x₀ hx₀⟩
    have hle : S.card ≤ g := (Finset.card_le_card hsub).trans (hCard (∑ i, x₀ i • a i))
    omega

/-- For `1 ≤ h`, `a : Fin n → G` is a $B_h$-vector if and only if the linear combination map
`x ↦ ∑ i, x i • a i` is injective on `Set.natSimplex h n`. -/
theorem isBhVector_iff_injOn_natSimplex {n h : ℕ} (hh : 1 ≤ h) {a : Fin n → G} :
    IsBhVector h a ↔ Set.InjOn (fun x : Fin n → ℕ ↦ ∑ i, x i • a i) (Set.natSimplex h n) := by
  rw [← isBhgVector_one_iff, isBhgVector_iff_forall_powersetCard]
  constructor
  · rintro ⟨_, hPow⟩ x hx y hy hsum
    by_contra hxy
    have hmem : ({x, y} : Finset (Fin n → ℕ)) ∈ (Finset.natSimplex h n).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_natSimplex_iff.mpr hx
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_natSimplex_iff.mpr hy
    refine hPow {x, y} hmem fun u hu v hv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact hsum
    · exact hsum.symm
    · rfl
  · intro hInj
    have ha_inj : Function.Injective a := by
      intro i j haij
      by_contra hij
      let u : Fin n → ℕ := Pi.single i (h - 1)
      let v : Fin n → ℕ := Pi.single j 1
      let x : Fin n → ℕ := Pi.single i h
      let y : Fin n → ℕ := u + v
      have hx : x ∈ Set.natSimplex h n := by
        rw [Set.mem_natSimplex_iff, Fintype.sum_eq_single i]
        · simp [x]
        · intro k hki
          simp [x, Pi.single_eq_of_ne hki]
      have hy : y ∈ Set.natSimplex h n := by
        have hu_sum : ∑ k : Fin n, u k = h - 1 := by
          rw [Fintype.sum_eq_single i]
          · simp [u]
          · intro k hki
            simp [u, Pi.single_eq_of_ne hki]
        have hv_sum : ∑ k : Fin n, v k = 1 := by
          rw [Fintype.sum_eq_single j]
          · simp [v]
          · intro k hkj
            simp [v, Pi.single_eq_of_ne hkj]
        rw [Set.mem_natSimplex_iff]
        simp only [y, Pi.add_apply, Finset.sum_add_distrib, hu_sum, hv_sum]
        omega
      have hx_sum : ∑ k : Fin n, x k • a k = h • a i := by
        rw [Fintype.sum_eq_single i]
        · simp [x]
        · intro k hki
          simp [x, Pi.single_eq_of_ne hki]
      have hy_sum : ∑ k : Fin n, y k • a k = h • a i := by
        simp only [y, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
        have h1 : ∑ k : Fin n, u k • a k = (h - 1) • a i := by
          rw [Fintype.sum_eq_single i]
          · simp [u]
          · intro k hki
            simp [u, Pi.single_eq_of_ne hki]
        have h2 : ∑ k : Fin n, v k • a k = 1 • a j := by
          rw [Fintype.sum_eq_single j]
          · simp [v]
          · intro k hkj
            simp [v, Pi.single_eq_of_ne hkj]
        rw [h1, h2, ← haij, ← add_nsmul, Nat.sub_add_cancel hh]
      have hxy : x = y := hInj hx hy (hx_sum.trans hy_sum.symm)
      have hxj : x j = y j := congrFun hxy j
      simp [x, y, u, v, Pi.single_eq_of_ne (Ne.symm hij)] at hxj
    refine ⟨ha_inj, fun S hS hEq ↦ ?_⟩
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS.2
    have hx : x ∈ Set.natSimplex h n :=
      Finset.mem_natSimplex_iff.mp (hS.1 (Finset.mem_insert_self x {y}))
    have hy : y ∈ Set.natSimplex h n :=
      Finset.mem_natSimplex_iff.mp (hS.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact hxy (hInj hx hy (hEq x (Finset.mem_insert_self x {y}) y
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))))

/-- Reindexing a $B_h[g]$-vector along an equivalence of `Fin` index types preserves the
$B_h[g]$-vector property. -/
theorem IsBhgVector.comp_equiv {m n h g : ℕ} {a : Fin n → G} (ha : IsBhgVector h g a)
    (e : Fin m ≃ Fin n) : IsBhgVector h g (a ∘ e) :=
  ⟨ha.1.comp e.injective, by rw [e.surjective.range_comp]; exact ha.2⟩

/-- Equivalence invariance of `IsBhgVector` under reindexing along `e : Fin m ≃ Fin n`. -/
theorem isBhgVector_comp_equiv_iff {m n h g : ℕ} {a : Fin n → G} (e : Fin m ≃ Fin n) :
    IsBhgVector h g (a ∘ e) ↔ IsBhgVector h g a :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Reindexing a $B_h$-vector along an equivalence of `Fin` index types preserves the $B_h$-vector
property. -/
theorem IsBhVector.comp_equiv {m n h : ℕ} {a : Fin n → G} (ha : IsBhVector h a)
    (e : Fin m ≃ Fin n) : IsBhVector h (a ∘ e) :=
  ⟨ha.1.comp e.injective, by rw [e.surjective.range_comp]; exact ha.2⟩

/-- Equivalence invariance of `IsBhVector` under reindexing along `e : Fin m ≃ Fin n`. -/
theorem isBhVector_comp_equiv_iff {m n h : ℕ} {a : Fin n → G} (e : Fin m ≃ Fin n) :
    IsBhVector h (a ∘ e) ↔ IsBhVector h a :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Permutation invariance of membership in `bhVectorSet G n h`. -/
@[simp high]
theorem mem_bhVectorSet_comp_perm_iff {n h : ℕ} {a : Fin n → G} (σ : Equiv.Perm (Fin n)) :
    a ∘ σ ∈ bhVectorSet G n h ↔ a ∈ bhVectorSet G n h :=
  isBhVector_comp_equiv_iff σ

/-- Enlarging the multiplicity bound `g` preserves the $B_h[g]$-vector property. -/
theorem IsBhgVector.mono_bound {n h g₁ g₂ : ℕ} {a : Fin n → G} (hg : g₁ ≤ g₂)
    (ha : IsBhgVector h g₁ a) : IsBhgVector h g₂ a :=
  ⟨ha.1, ha.2.mono_bound hg⟩

/-- Monotonicity of `bhgVectorSet` in the multiplicity parameter `g`. -/
theorem bhgVectorSet_subset_bhgVectorSet {n h g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) :
    bhgVectorSet G n h g₁ ⊆ bhgVectorSet G n h g₂ :=
  fun _ ha ↦ ha.mono_bound hg

/-- Every $B_h$-vector is a $B_h[g]$-vector whenever `1 ≤ g`. -/
theorem IsBhVector.isBhgVector {n h g : ℕ} {a : Fin n → G} (hg : 1 ≤ g) (ha : IsBhVector h a) :
    IsBhgVector h g a :=
  (isBhgVector_one_iff.mpr ha).mono_bound hg

/-- Whenever `1 ≤ g`, `bhVectorSet G n h` is contained in `bhgVectorSet G n h g`. -/
theorem bhVectorSet_subset_bhgVectorSet {n h g : ℕ} (hg : 1 ≤ g) :
    bhVectorSet G n h ⊆ bhgVectorSet G n h g :=
  fun _ ha ↦ ha.isBhgVector hg

/-- For `1 ≤ h`, every $B_{h+1}$-vector is also a $B_h$-vector. -/
theorem IsBhVector.of_succ {n h : ℕ} (hh : 1 ≤ h) {a : Fin n → G}
    (ha : IsBhVector (h + 1) a) : IsBhVector h a :=
  ⟨ha.1, ha.2.of_succ hh⟩

/-- For `1 ≤ h`, `bhVectorSet G n (h + 1)` is contained in `bhVectorSet G n h`. -/
theorem bhVectorSet_succ_subset {n h : ℕ} (hh : 1 ≤ h) :
    bhVectorSet G n (h + 1) ⊆ bhVectorSet G n h :=
  fun _ ha ↦ ha.of_succ hh

/-- For `1 ≤ h` and `1 ≤ n`, no vector has multiplicity bound `g = 0`:
`bhgVectorSet G n h 0 = ∅`. -/
theorem bhgVectorSet_zero_eq_empty {n h : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) :
    bhgVectorSet G n h 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  have hempty : Set.range a = ∅ := (Set.isAddSidonOfOrder_zero_bound_iff hh).mp ha.2
  have hmem : a ⟨0, hn⟩ ∈ Set.range a := ⟨⟨0, hn⟩, rfl⟩
  rw [hempty] at hmem
  exact hmem

end SymmetriesAndCharacterizations

/-! ### Injective Homomorphism Transfer, Scalar Dilations, and Base-$(h+2)$ Construction -/

section HomAndSemiring

private lemma isBhgVector_comp_injective_iff {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {n h g : ℕ} (f : G →+ H) (hf : Function.Injective f) {a : Fin n → G} :
    IsBhgVector h g (f ∘ a) ↔ IsBhgVector h g a := by
  rw [isBhgVector_iff_forall_powersetCard, isBhgVector_iff_forall_powersetCard, hf.of_comp_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun S _ ↦ not_congr <|
    forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  simp only [Function.comp_apply, ← map_nsmul, ← map_sum, hf.eq_iff]

private lemma isBhVector_comp_injective_iff {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {n h : ℕ} (f : G →+ H) (hf : Function.Injective f) {a : Fin n → G} :
    IsBhVector h (f ∘ a) ↔ IsBhVector h a := by
  rw [← isBhgVector_one_iff, ← isBhgVector_one_iff]
  exact isBhgVector_comp_injective_iff f hf

private lemma nsmul_mul_left_comm {R : Type*} [Semiring R] (c r : R) (k : ℕ) :
    k • (c * r) = c * (k • r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, ih, mul_add]

/-- Over a semiring with cancellative multiplication by nonzero elements, scaling by `c ≠ 0`
preserves and reflects the $B_h[g]$-vector property. -/
theorem isBhgVector_smul_iff {R : Type*} [Semiring R] [IsCancelMulZero R] {n h g : ℕ}
    {c : R} (hc : c ≠ 0) {a : Fin n → R} :
    IsBhgVector h g (c • a) ↔ IsBhgVector h g a := by
  have hc_inj : Function.Injective (c * · : R → R) := mul_right_injective₀ hc
  have hca : c • a = (c * ·) ∘ a := funext fun i ↦ smul_eq_mul c (a i)
  rw [hca, isBhgVector_iff_forall_powersetCard, isBhgVector_iff_forall_powersetCard,
    hc_inj.of_comp_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun S _ ↦ not_congr <|
    forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  simp only [Function.comp_apply, nsmul_mul_left_comm, ← Finset.mul_sum, hc_inj.eq_iff]

/-- Over a semiring with cancellative multiplication by nonzero elements, scaling by `c ≠ 0`
preserves and reflects the $B_h$-vector property. -/
theorem isBhVector_smul_iff {R : Type*} [Semiring R] [IsCancelMulZero R] {n h : ℕ}
    {c : R} (hc : c ≠ 0) {a : Fin n → R} :
    IsBhVector h (c • a) ↔ IsBhVector h a := by
  rw [← isBhgVector_one_iff, ← isBhgVector_one_iff]
  exact isBhgVector_smul_iff hc

/-- The $(h+2)$-adic geometric vector `i ↦ (h + 2) ^ (i : ℕ)` in a semiring `R`. -/
def baseBhVector (R : Type*) [Semiring R] (h n : ℕ) : Fin n → R :=
  fun i : Fin n ↦ ((h + 2 : ℕ) ^ (i : ℕ) : R)

/-- Definitional unfolding of `baseBhVector`. -/
theorem baseBhVector_def (R : Type*) [Semiring R] (h n : ℕ) :
    baseBhVector R h n = fun i : Fin n ↦ ((h + 2 : ℕ) ^ (i : ℕ) : R) :=
  rfl

/-- Coordinate evaluation of `baseBhVector R h n`. -/
@[simp, grind =]
theorem baseBhVector_apply (R : Type*) [Semiring R] (h n : ℕ) (i : Fin n) :
    baseBhVector R h n i = ((h + 2 : ℕ) ^ (i : ℕ) : R) :=
  rfl

private lemma eq_of_sum_mul_pow_eq {B : ℕ} :
    ∀ {n : ℕ} {x y : Fin n → ℕ},
      (∀ i, x i < B) → (∀ i, y i < B) →
      ∑ i : Fin n, x i * B ^ (i : ℕ) = ∑ i : Fin n, y i * B ^ (i : ℕ) → x = y
  | 0, x, y, _, _, _ => funext fun i ↦ Fin.elim0 i
  | n + 1, x, y, hx, hy, hsum => by
    have hpow : ∀ z : Fin (n + 1) → ℕ,
        ∑ i : Fin (n + 1), z i * B ^ (i : ℕ) =
          z 0 + B * ∑ i : Fin n, z i.succ * B ^ (i : ℕ) := fun z ↦ by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      refine congrArg (z 0 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hpow x, hpow y] at hsum
    have hx0_lt : x 0 < B := hx 0
    have hy0_lt : y 0 < B := hy 0
    have h0 : x 0 = y 0 := by
      have hmod := congrArg (· % B) hsum
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx0_lt, Nat.mod_eq_of_lt hy0_lt] at hmod
    have htail_mul : B * ∑ i : Fin n, x i.succ * B ^ (i : ℕ) =
        B * ∑ i : Fin n, y i.succ * B ^ (i : ℕ) :=
      Nat.add_left_cancel (h0 ▸ hsum)
    have hB_pos : 0 < B := Nat.zero_lt_of_lt hx0_lt
    have htail_eq : (x ∘ Fin.succ) = (y ∘ Fin.succ) :=
      eq_of_sum_mul_pow_eq (fun i ↦ hx i.succ) (fun i ↦ hy i.succ)
        (Nat.eq_of_mul_eq_mul_left hB_pos htail_mul)
    funext i
    refine Fin.cases h0 (fun j ↦ congrFun htail_eq j) i

/-- Over any characteristic-zero semiring `R`, the $(h+2)$-adic power vector `baseBhVector R h n`
is a $B_h$-vector for all `h, n : ℕ`. -/
theorem isBhVector_baseBhVector (R : Type*) [Semiring R] [CharZero R] (h n : ℕ) :
    IsBhVector h (baseBhVector R h n) := by
  have hcast : baseBhVector R h n = (Nat.castAddMonoidHom R) ∘ baseBhVector ℕ h n := by
    funext i
    simp
  rw [hcast, isBhVector_comp_injective_iff (Nat.castAddMonoidHom R) Nat.cast_injective]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [isBhVector_zero_iff]
    intro i j hij
    simp only [baseBhVector_apply, Nat.cast_id] at hij
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 0 + 2) hij)
  · rw [isBhVector_iff_injOn_natSimplex hh]
    intro x hx y hy hsum
    simp only [baseBhVector_apply, Nat.cast_id, smul_eq_mul] at hsum
    exact eq_of_sum_mul_pow_eq
      (fun i ↦ Nat.lt_of_le_of_lt (Set.le_of_mem_natSimplex hx i) (by omega))
      (fun i ↦ Nat.lt_of_le_of_lt (Set.le_of_mem_natSimplex hy i) (by omega))
      hsum

/-- Membership form of `isBhVector_baseBhVector`. -/
theorem baseBhVector_mem_bhVectorSet (R : Type*) [Semiring R] [CharZero R] (h n : ℕ) :
    baseBhVector R h n ∈ bhVectorSet R n h :=
  isBhVector_baseBhVector R h n

end HomAndSemiring

/-! ### Concrete Benchmarks in $\mathbb{R}^3$ and $\mathbb{C}^3$ -/

section Benchmarks

/-- The vector `![0, 1, I]` in `ℂ³` belongs to `bhInfVectorSet ℂ 3`, i.e., is a $B_h$-vector for
every order `1 ≤ h`. -/
theorem complex_witness_mem_bhInfVectorSet :
    ![(0 : ℂ), 1, Complex.I] ∈ bhInfVectorSet ℂ 3 := by
  rw [mem_bhInfVectorSet_iff]
  intro h hh
  rw [isBhVector_iff_injOn_natSimplex hh]
  intro x hx y hy hsum
  dsimp only at hsum
  have ha0 : (![(0 : ℂ), 1, Complex.I] : Fin 3 → ℂ) 0 = 0 := rfl
  have ha1 : (![(0 : ℂ), 1, Complex.I] : Fin 3 → ℂ) 1 = 1 := rfl
  have ha2 : (![(0 : ℂ), 1, Complex.I] : Fin 3 → ℂ) 2 = Complex.I := rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ha0, ha1, ha2, smul_zero, zero_add, smul_zero,
    zero_add, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hsum
  have h1 : x 1 = y 1 := by
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre
    exact_mod_cast hre
  have h2 : x 2 = y 2 := by
    have him := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.natCast_re, Complex.I_re, mul_zero, add_zero, zero_add] at him
    exact_mod_cast him
  have hx_sum : x 0 + x 1 + x 2 = h := by
    simpa [Fin.sum_univ_three, add_assoc] using Set.mem_natSimplex_iff.mp hx
  have hy_sum : y 0 + y 1 + y 2 = h := by
    simpa [Fin.sum_univ_three, add_assoc] using Set.mem_natSimplex_iff.mp hy
  have h0 : x 0 = y 0 := by omega
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma nat_ap_not_isBhVector : ¬ IsBhVector 2 ![(1 : ℕ), 2, 3] := by
  rw [isBhVector_iff_injOn_natSimplex (by decide : 1 ≤ 2)]
  intro hInj
  have hx : (![1, 0, 1] : Fin 3 → ℕ) ∈ Set.natSimplex 2 3 := by
    simp [Set.mem_natSimplex_iff, Fin.sum_univ_three]
  have hy : (![0, 2, 0] : Fin 3 → ℕ) ∈ Set.natSimplex 2 3 := by
    simp [Set.mem_natSimplex_iff, Fin.sum_univ_three]
  have hsum : ∑ i : Fin 3, (![1, 0, 1] : Fin 3 → ℕ) i • (![(1 : ℕ), 2, 3] i) =
      ∑ i : Fin 3, (![0, 2, 0] : Fin 3 → ℕ) i • (![(1 : ℕ), 2, 3] i) := by
    decide
  have hxy := congrFun (hInj hx hy hsum) 0
  simp at hxy

/-- The $3$-term arithmetic progression `![1, 2, 3]` in `ℝ³` is not a $B_2$-vector. -/
theorem real_ap_notMem_bhVectorSet :
    ![(1 : ℝ), 2, 3] ∉ bhVectorSet ℝ 3 2 := by
  have hcast : (![(1 : ℝ), 2, 3] : Fin 3 → ℝ) =
      (Nat.castAddMonoidHom ℝ) ∘ ![(1 : ℕ), 2, 3] := by
    funext i
    fin_cases i <;> norm_num
  rw [mem_bhVectorSet_iff, hcast,
    isBhVector_comp_injective_iff (Nat.castAddMonoidHom ℝ) Nat.cast_injective]
  exact nat_ap_not_isBhVector

/-- The $3$-term arithmetic progression `![1, 2, 3]` in `ℂ³` is not a $B_2$-vector. -/
theorem complex_ap_notMem_bhVectorSet :
    ![(1 : ℂ), 2, 3] ∉ bhVectorSet ℂ 3 2 := by
  have hcast : (![(1 : ℂ), 2, 3] : Fin 3 → ℂ) =
      (Nat.castAddMonoidHom ℂ) ∘ ![(1 : ℕ), 2, 3] := by
    funext i
    fin_cases i <;> norm_num
  rw [mem_bhVectorSet_iff, hcast,
    isBhVector_comp_injective_iff (Nat.castAddMonoidHom ℂ) Nat.cast_injective]
  exact nat_ap_not_isBhVector

/-- The $3$-term arithmetic progression `![1, 2, 3]` in `ℝ³` is a $B_2[2]$-vector. -/
theorem real_ap_mem_bhgVectorSet :
    ![(1 : ℝ), 2, 3] ∈ bhgVectorSet ℝ 3 2 2 := by
  have hcast : (![(1 : ℝ), 2, 3] : Fin 3 → ℝ) =
      (Nat.castAddMonoidHom ℝ) ∘ ![(1 : ℕ), 2, 3] := by
    funext i; fin_cases i <;> norm_num
  rw [mem_bhgVectorSet_iff, hcast,
    isBhgVector_comp_injective_iff (Nat.castAddMonoidHom ℝ) Nat.cast_injective,
    isBhgVector_iff_forall_powersetCard]
  decide

end Benchmarks

end Papers.arxiv_2502_21272
