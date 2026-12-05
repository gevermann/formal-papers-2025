module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Upper and Lower Means on Discrete Commutative Groups

This module formalizes the core `ℓ^∞(G, ℝ)` operations and Section 2 ("Upper and lower means") of
Sz. Gy. Révész and I. Z. Ruzsa, *Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 138–286).

Bounded real-valued functions on an additive commutative group `G` are represented on the
canonical Mathlib carrier `ℓ^∞(G, ℝ)` (`lp (fun _ : G ↦ ℝ) ∞`).

## Main declarations

* `Papers.arxiv_2511_18064.const`: constant bounded function on `G`.
* `Papers.arxiv_2511_18064.bddAbove_range`, `Papers.arxiv_2511_18064.bddBelow_range`,
  `Papers.arxiv_2511_18064.apply_le_norm`, `Papers.arxiv_2511_18064.neg_norm_le_apply`,
  `Papers.arxiv_2511_18064.abs_apply_le_norm`: pointwise norm bounds for `ℓ^∞(G, ℝ)`.
* `Papers.arxiv_2511_18064.supVal`, `Papers.arxiv_2511_18064.infVal`: supremum and infimum of
  a bounded function on `G`.
* `Papers.arxiv_2511_18064.posPart`: positive part `x ↦ max (f x) 0` on `ℓ^∞(G, ℝ)`.
* `Papers.arxiv_2511_18064.indicator`: indicator function `1_A` in `ℓ^∞(G, ℝ)`.
* `Papers.arxiv_2511_18064.translate`: translation `x ↦ f (x + t)` on `ℓ^∞(G, ℝ)`.
* `Papers.arxiv_2511_18064.IsUpperMean`: Definition 2.1 (upper mean on `ℓ^∞(G, ℝ)`).
* `Papers.arxiv_2511_18064.isUpperMean_of_negativity`: Statement 2.2 (negativity suffices for
  monotonicity).
* `Papers.arxiv_2511_18064.dyadicAvg`: iterated dyadic averaging operator.
* `Papers.arxiv_2511_18064.isUpperMean_iff_restricted_subtractivity`: Statement 2.5 (restricted
  subtractivity characterization of upper means).
* `Papers.arxiv_2511_18064.IsLowerMean`, `Papers.arxiv_2511_18064.conjugateMean`: Definition 2.7
  and the conjugate duality between upper and lower means.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Topology lp

variable {G : Type*}

/-! ### Canonical operations on `ℓ^∞(G, ℝ)` -/

/-- The constant bounded real-valued function `x ↦ c` on `G` as an element of `ℓ^∞(G, ℝ)`. -/
def const (G : Type*) (c : ℝ) : ℓ^∞(G, ℝ) :=
  ⟨fun _ ↦ c, memℓp_infty ⟨‖c‖, by rintro _ ⟨_, rfl⟩; rfl⟩⟩

theorem const_def (G : Type*) (c : ℝ) :
    const G c = ⟨fun _ ↦ c, memℓp_infty ⟨‖c‖, by rintro _ ⟨_, rfl⟩; rfl⟩⟩ := by
  rfl

@[simp]
theorem const_apply (c : ℝ) (x : G) : const G c x = c := by
  rfl

@[simp]
theorem const_zero : const G 0 = 0 := by
  ext x
  simp

@[simp]
theorem const_add (c d : ℝ) : const G (c + d) = const G c + const G d := by
  ext x
  simp

@[simp]
theorem const_sub (c d : ℝ) : const G (c - d) = const G c - const G d := by
  ext x
  simp

@[simp]
theorem const_neg (c : ℝ) : const G (-c) = -const G c := by
  ext x
  simp

@[simp]
theorem const_smul (a c : ℝ) : const G (a * c) = a • const G c := by
  ext x
  simp

@[simp]
theorem norm_const [Nonempty G] (c : ℝ) : ‖const G c‖ = |c| := by
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (abs_nonneg c) fun x ↦ ?_
    simp [Real.norm_eq_abs]
  · obtain ⟨x⟩ := ‹Nonempty G›
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (const G c) x

/-- Pointwise boundedness above of a function `f : ℓ^∞(G, ℝ)`. -/
theorem bddAbove_range (f : ℓ^∞(G, ℝ)) : BddAbove (range fun x : G ↦ f x) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self (f x)).trans (by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x)

/-- Pointwise boundedness below of a function `f : ℓ^∞(G, ℝ)`. -/
theorem bddBelow_range (f : ℓ^∞(G, ℝ)) : BddBelow (range fun x : G ↦ f x) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h : |f x| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x
  exact neg_le_of_abs_le h

/-- Pointwise upper bound `f x ≤ ‖f‖` for `f : ℓ^∞(G, ℝ)`. -/
theorem apply_le_norm (f : ℓ^∞(G, ℝ)) (x : G) : f x ≤ ‖f‖ :=
  (le_abs_self (f x)).trans (by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x)

/-- Pointwise lower bound `-‖f‖ ≤ f x` for `f : ℓ^∞(G, ℝ)`. -/
theorem neg_norm_le_apply (f : ℓ^∞(G, ℝ)) (x : G) : -‖f‖ ≤ f x :=
  neg_le_of_abs_le (by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x)

/-- Pointwise absolute value bound `|f x| ≤ ‖f‖` for `f : ℓ^∞(G, ℝ)`. -/
theorem abs_apply_le_norm (f : ℓ^∞(G, ℝ)) (x : G) : |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x

/-- The supremum `sup_{x ∈ G} f(x)` of a bounded function `f : ℓ^∞(G, ℝ)`. -/
def supVal (f : ℓ^∞(G, ℝ)) : ℝ :=
  ⨆ x : G, f x

theorem supVal_def (f : ℓ^∞(G, ℝ)) : supVal f = ⨆ x : G, f x := by
  rfl

/-- The infimum `inf_{x ∈ G} f(x)` of a bounded function `f : ℓ^∞(G, ℝ)`. -/
def infVal (f : ℓ^∞(G, ℝ)) : ℝ :=
  ⨅ x : G, f x

theorem infVal_def (f : ℓ^∞(G, ℝ)) : infVal f = ⨅ x : G, f x := by
  rfl

theorem le_supVal (f : ℓ^∞(G, ℝ)) (x : G) : f x ≤ supVal f :=
  le_ciSup (bddAbove_range f) x

theorem infVal_le (f : ℓ^∞(G, ℝ)) (x : G) : infVal f ≤ f x :=
  ciInf_le (bddBelow_range f) x

theorem supVal_le_iff [Nonempty G] {f : ℓ^∞(G, ℝ)} {c : ℝ} :
    supVal f ≤ c ↔ ∀ x : G, f x ≤ c :=
  ciSup_le_iff (bddAbove_range f)

theorem le_infVal_iff [Nonempty G] {f : ℓ^∞(G, ℝ)} {c : ℝ} :
    c ≤ infVal f ↔ ∀ x : G, c ≤ f x :=
  le_ciInf_iff (bddBelow_range f)

theorem infVal_le_supVal [Nonempty G] (f : ℓ^∞(G, ℝ)) : infVal f ≤ supVal f := by
  obtain ⟨x⟩ := ‹Nonempty G›
  exact (infVal_le f x).trans (le_supVal f x)

@[simp]
theorem supVal_const [Nonempty G] (c : ℝ) : supVal (const G c) = c := by
  rw [supVal_def]
  exact ciSup_const

@[simp]
theorem infVal_const [Nonempty G] (c : ℝ) : infVal (const G c) = c := by
  rw [infVal_def]
  exact ciInf_const

theorem infVal_neg [Nonempty G] (f : ℓ^∞(G, ℝ)) : infVal (-f) = -supVal f := by
  apply le_antisymm
  · rw [le_neg, supVal_le_iff]
    intro x
    have hx := infVal_le (-f) x
    change infVal (-f) ≤ -(f x) at hx
    linarith
  · rw [le_infVal_iff]
    intro x
    have hx := le_supVal f x
    change -(supVal f) ≤ -(f x)
    linarith

theorem supVal_neg [Nonempty G] (f : ℓ^∞(G, ℝ)) : supVal (-f) = -infVal f := by
  have h := infVal_neg (-f)
  rw [neg_neg] at h
  linarith

theorem supVal_add_const [Nonempty G] (f : ℓ^∞(G, ℝ)) (c : ℝ) :
    supVal (f + const G c) = supVal f + c := by
  apply le_antisymm
  · rw [supVal_le_iff]
    intro x
    exact add_le_add_left (le_supVal f x) c
  · have h : supVal f ≤ supVal (f + const G c) - c := by
      rw [supVal_le_iff]
      intro x
      have hx := le_supVal (f + const G c) x
      change f x + c ≤ supVal (f + const G c) at hx
      linarith
    linarith

/-- The positive part `f^+(x) = max(f(x), 0)` of a bounded function `f : ℓ^∞(G, ℝ)`
(`banach-ruzsa-v4.tex` lines 746–748). -/
def posPart (f : ℓ^∞(G, ℝ)) : ℓ^∞(G, ℝ) :=
  ⟨fun x ↦ max (f x) 0, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨x, rfl⟩
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (apply_le_norm f x) (norm_nonneg f)⟩⟩

@[simp]
theorem posPart_apply (f : ℓ^∞(G, ℝ)) (x : G) : posPart f x = max (f x) 0 := by
  rfl

theorem posPart_nonneg (f : ℓ^∞(G, ℝ)) (x : G) : 0 ≤ posPart f x := by
  rw [posPart_apply]
  exact le_max_right (f x) 0

theorem self_le_posPart (f : ℓ^∞(G, ℝ)) (x : G) : f x ≤ posPart f x := by
  rw [posPart_apply]
  exact le_max_left (f x) 0

theorem posPart_eq_self_of_nonneg {f : ℓ^∞(G, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    posPart f = f := by
  ext x
  rw [posPart_apply]
  exact max_eq_left (hf x)

/-- The indicator function `1_A` of a subset `A ⊆ G` as an element of `ℓ^∞(G, ℝ)`
(`banach-ruzsa-v4.tex` line 48 and lines 916–922). -/
def indicator (A : Set G) : ℓ^∞(G, ℝ) :=
  ⟨A.indicator (fun _ ↦ (1 : ℝ)), memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ A <;> simp [hx]⟩⟩

@[simp]
theorem indicator_apply (A : Set G) (x : G) :
    indicator A x = A.indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

theorem indicator_apply_of_mem {A : Set G} {x : G} (hx : x ∈ A) :
    indicator A x = 1 := by
  rw [indicator_apply]
  exact Set.indicator_of_mem hx _

theorem indicator_apply_of_notMem {A : Set G} {x : G} (hx : x ∉ A) :
    indicator A x = 0 := by
  rw [indicator_apply]
  exact Set.indicator_of_notMem hx _

theorem indicator_nonneg (A : Set G) (x : G) : 0 ≤ indicator A x := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem indicator_le_one (A : Set G) (x : G) : indicator A x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

@[simp]
theorem indicator_empty : indicator (∅ : Set G) = 0 := by
  ext x
  simp

@[simp]
theorem indicator_univ : indicator (Set.univ : Set G) = const G 1 := by
  ext x
  simp

theorem indicator_compl (A : Set G) : indicator Aᶜ = const G 1 - indicator A := by
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

theorem indicator_mono {A B : Set G} (hAB : A ⊆ B) (x : G) :
    indicator A x ≤ indicator B x := by
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · rw [indicator_apply_of_notMem hx]
    exact indicator_nonneg B x

theorem indicator_union_le (A B : Set G) (x : G) :
    indicator (A ∪ B) x ≤ indicator A x + indicator B x := by
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

theorem indicator_union_of_disjoint {A B : Set G} (hAB : Disjoint A B) :
    indicator (A ∪ B) = indicator A + indicator B := by
  ext x
  by_cases hA : x ∈ A
  · have hB : x ∉ B := Disjoint.notMem_of_mem_left hAB hA
    simp [hA, hB]
  · by_cases hB : x ∈ B <;> simp [hA, hB]

/-- The conjugate functional `(conjugateMean M)(f) = -M(-f)`
(`banach-ruzsa-v4.tex` lines 282–285). -/
def conjugateMean (M : ℓ^∞(G, ℝ) → ℝ) (f : ℓ^∞(G, ℝ)) : ℝ :=
  -M (-f)

theorem conjugateMean_def (M : ℓ^∞(G, ℝ) → ℝ) (f : ℓ^∞(G, ℝ)) :
    conjugateMean M f = -M (-f) := by
  rfl

@[simp]
theorem conjugateMean_apply (M : ℓ^∞(G, ℝ) → ℝ) (f : ℓ^∞(G, ℝ)) :
    conjugateMean M f = -M (-f) := by
  rfl

@[simp]
theorem conjugateMean_conjugateMean (M : ℓ^∞(G, ℝ) → ℝ) :
    conjugateMean (conjugateMean M) = M := by
  ext f
  simp

variable [AddCommGroup G]

/-- Translation `(translate t f)(x) = f(x + t)` on `ℓ^∞(G, ℝ)`. -/
def translate (t : G) (f : ℓ^∞(G, ℝ)) : ℓ^∞(G, ℝ) :=
  ⟨fun x ↦ f (x + t), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨x, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (x + t)⟩⟩

@[simp]
theorem translate_apply (t : G) (f : ℓ^∞(G, ℝ)) (x : G) :
    translate t f x = f (x + t) := by
  rfl

@[simp]
theorem translate_zero (f : ℓ^∞(G, ℝ)) : translate (0 : G) f = f := by
  ext x
  simp

theorem translate_translate (s t : G) (f : ℓ^∞(G, ℝ)) :
    translate s (translate t f) = translate (s + t) f := by
  ext x
  simp [add_assoc]

@[simp]
theorem translate_const (t : G) (c : ℝ) : translate t (const G c) = const G c := by
  ext x
  simp

@[simp]
theorem translate_add (t : G) (f g : ℓ^∞(G, ℝ)) :
    translate t (f + g) = translate t f + translate t g := by
  ext x
  simp

@[simp]
theorem translate_sub (t : G) (f g : ℓ^∞(G, ℝ)) :
    translate t (f - g) = translate t f - translate t g := by
  ext x
  simp

@[simp]
theorem translate_neg (t : G) (f : ℓ^∞(G, ℝ)) :
    translate t (-f) = -translate t f := by
  ext x
  simp

@[simp]
theorem translate_smul (t : G) (c : ℝ) (f : ℓ^∞(G, ℝ)) :
    translate t (c • f) = c • translate t f := by
  ext x
  simp

theorem translate_finset_sum {ι : Type*} (t : G) (s : Finset ι) (f : ι → ℓ^∞(G, ℝ)) :
    translate t (∑ i ∈ s, f i) = ∑ i ∈ s, translate t (f i) := by
  ext x
  rw [translate_apply, lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [translate_apply]

@[simp]
theorem norm_translate (t : G) (f : ℓ^∞(G, ℝ)) : ‖translate t f‖ = ‖f‖ := by
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (norm_nonneg f) fun x ↦ ?_
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (x + t)
  · refine lp.norm_le_of_forall_le (norm_nonneg (translate t f)) fun x ↦ ?_
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (translate t f) (x - t)
    simpa using h

@[simp]
theorem supVal_translate (t : G) (f : ℓ^∞(G, ℝ)) :
    supVal (translate t f) = supVal f := by
  apply le_antisymm
  · rw [supVal_le_iff]
    intro x
    exact le_supVal f (x + t)
  · rw [supVal_le_iff]
    intro x
    simpa using le_supVal (translate t f) (x - t)

@[simp]
theorem infVal_translate (t : G) (f : ℓ^∞(G, ℝ)) :
    infVal (translate t f) = infVal f := by
  apply le_antisymm
  · rw [le_infVal_iff]
    intro x
    simpa using infVal_le (translate t f) (x - t)
  · rw [le_infVal_iff]
    intro x
    rw [translate_apply]
    exact infVal_le f (x + t)

/-! ### Section 2: Upper and lower means -/

/-- **Definition 2.1** (`banach-ruzsa-v4.tex` lines 142–157):
A functional `Mbar : ℓ^∞(G, ℝ) → ℝ` is an *upper mean* if it satisfies:
* (a) Norming: `Mbar (const G c) = c`;
* (b) Monotonicity: if `∀ x, f x ≤ g x`, then `Mbar f ≤ Mbar g`;
* (c) Homogeneity: if `0 ≤ c`, then `Mbar (c • g) = c * Mbar g`;
* (d) Restricted additivity: `Mbar (f + translate t f) = 2 * Mbar f`;
* (e) Subadditivity: `Mbar (f + g) ≤ Mbar f + Mbar g`. -/
structure IsUpperMean (Mbar : ℓ^∞(G, ℝ) → ℝ) : Prop where
  norming : ∀ c : ℝ, Mbar (const G c) = c
  mono : ∀ ⦃f g : ℓ^∞(G, ℝ)⦄, (∀ x : G, f x ≤ g x) → Mbar f ≤ Mbar g
  homog : ∀ (c : ℝ) (g : ℓ^∞(G, ℝ)), 0 ≤ c → Mbar (c • g) = c * Mbar g
  restricted_add : ∀ (f : ℓ^∞(G, ℝ)) (t : G), Mbar (f + translate t f) = 2 * Mbar f
  subadd : ∀ f g : ℓ^∞(G, ℝ), Mbar (f + g) ≤ Mbar f + Mbar g

theorem isUpperMean_iff {Mbar : ℓ^∞(G, ℝ) → ℝ} :
    IsUpperMean Mbar ↔
      (∀ c : ℝ, Mbar (const G c) = c) ∧
      (∀ f g : ℓ^∞(G, ℝ), (∀ x : G, f x ≤ g x) → Mbar f ≤ Mbar g) ∧
      (∀ (c : ℝ) (g : ℓ^∞(G, ℝ)), 0 ≤ c → Mbar (c • g) = c * Mbar g) ∧
      (∀ (f : ℓ^∞(G, ℝ)) (t : G), Mbar (f + translate t f) = 2 * Mbar f) ∧
      (∀ f g : ℓ^∞(G, ℝ), Mbar (f + g) ≤ Mbar f + Mbar g) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- **Statement 2.2** (`banach-ruzsa-v4.tex` lines 171–179):
Instead of assumption (b) Monotonicity, the special case (b') Negativity
(`(∀ x, f x ≤ 0) → Mbar f ≤ 0`) suffices. -/
theorem isUpperMean_of_negativity {Mbar : ℓ^∞(G, ℝ) → ℝ}
    (hnorm : ∀ c : ℝ, Mbar (const G c) = c)
    (hneg : ∀ f : ℓ^∞(G, ℝ), (∀ x : G, f x ≤ 0) → Mbar f ≤ 0)
    (hhomog : ∀ (c : ℝ) (g : ℓ^∞(G, ℝ)), 0 ≤ c → Mbar (c • g) = c * Mbar g)
    (hrest : ∀ (f : ℓ^∞(G, ℝ)) (t : G), Mbar (f + translate t f) = 2 * Mbar f)
    (hsub : ∀ f g : ℓ^∞(G, ℝ), Mbar (f + g) ≤ Mbar f + Mbar g) :
    IsUpperMean Mbar where
  norming := hnorm
  mono := fun f g hfg ↦ by
    have h1 : f = g + (f - g) := (add_sub_cancel g f).symm
    have h2 : Mbar f ≤ Mbar g + Mbar (f - g) := by
      conv_lhs => rw [h1]
      exact hsub g (f - g)
    have h3 : Mbar (f - g) ≤ 0 := hneg (f - g) fun x ↦ sub_nonpos.mpr (hfg x)
    linarith
  homog := hhomog
  restricted_add := hrest
  subadd := hsub

namespace IsUpperMean

variable {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)

include hM

theorem map_zero : Mbar 0 = 0 := by
  simpa using hM.norming 0

theorem le_supVal (f : ℓ^∞(G, ℝ)) : Mbar f ≤ supVal f := by
  calc
    Mbar f ≤ Mbar (const G (supVal f)) := hM.mono fun x ↦ Papers.arxiv_2511_18064.le_supVal f x
    _ = supVal f := hM.norming (supVal f)

theorem infVal_le (f : ℓ^∞(G, ℝ)) : infVal f ≤ Mbar f := by
  calc
    infVal f = Mbar (const G (infVal f)) := (hM.norming (infVal f)).symm
    _ ≤ Mbar f := hM.mono fun x ↦ Papers.arxiv_2511_18064.infVal_le f x

theorem nonpos_of_nonpos {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, f x ≤ 0) : Mbar f ≤ 0 := by
  calc
    Mbar f ≤ Mbar 0 := hM.mono hf
    _ = 0 := hM.map_zero

theorem nonneg_of_nonneg {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, 0 ≤ f x) : 0 ≤ Mbar f := by
  calc
    0 = Mbar 0 := hM.map_zero.symm
    _ ≤ Mbar f := hM.mono hf

theorem add_const (f : ℓ^∞(G, ℝ)) (c : ℝ) : Mbar (f + const G c) = Mbar f + c := by
  apply le_antisymm
  · calc
      Mbar (f + const G c) ≤ Mbar f + Mbar (const G c) := hM.subadd f (const G c)
      _ = Mbar f + c := by rw [hM.norming c]
  · have h : Mbar f ≤ Mbar (f + const G c) + Mbar (const G (-c)) := by
      have heq : f = (f + const G c) + const G (-c) := by ext x; simp
      conv_lhs => rw [heq]
      exact hM.subadd (f + const G c) (const G (-c))
    rw [hM.norming (-c)] at h
    linarith

theorem sub_const (f : ℓ^∞(G, ℝ)) (c : ℝ) : Mbar (f - const G c) = Mbar f - c := by
  have heq : f - const G c = f + const G (-c) := by ext x; simp [sub_eq_add_neg]
  rw [heq, hM.add_const, sub_eq_add_neg]

/-- Consequence (L236): `|Mbar f - Mbar g| ≤ sup_{x ∈ G} |f(x) - g(x)| = ‖f - g‖`. -/
theorem abs_sub_le_norm (f g : ℓ^∞(G, ℝ)) : |Mbar f - Mbar g| ≤ ‖f - g‖ := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : ∀ x : G, f x ≤ (g + const G ‖f - g‖) x := fun x ↦ by
      have hx := apply_le_norm (f - g) x
      change f x - g x ≤ ‖f - g‖ at hx
      change f x ≤ g x + ‖f - g‖
      linarith
    have h2 := hM.mono h1
    rw [hM.add_const] at h2
    linarith
  · have h1 : ∀ x : G, g x ≤ (f + const G ‖f - g‖) x := fun x ↦ by
      have hx := neg_norm_le_apply (f - g) x
      change -‖f - g‖ ≤ f x - g x at hx
      change g x ≤ f x + ‖f - g‖
      linarith
    have h2 := hM.mono h1
    rw [hM.add_const] at h2
    linarith

theorem map_half_add_translate (f : ℓ^∞(G, ℝ)) (t : G) :
    Mbar ((2⁻¹ : ℝ) • (f + translate t f)) = Mbar f := by
  rw [hM.homog (2⁻¹ : ℝ) (f + translate t f) (by positivity), hM.restricted_add f t]
  ring

end IsUpperMean

/-! ### Dyadic averaging and Statement 2.5 (Restricted subtractivity) -/

/-- Iterated dyadic averaging operator `A_{t, n} f(x) = 2^{-n} ∑_{j=0}^{2^n - 1} f(x + j • t)`
from the proof of Theorem 2.6 (`banach-ruzsa-v4.tex` line 243). -/
def dyadicAvg (t : G) : ℕ → ℓ^∞(G, ℝ) → ℓ^∞(G, ℝ)
  | 0, f => f
  | n + 1, f =>
    let fn := dyadicAvg t n f
    (2⁻¹ : ℝ) • (fn + translate ((2 ^ n : ℕ) • t) fn)

theorem dyadicAvg_zero (t : G) (f : ℓ^∞(G, ℝ)) : dyadicAvg t 0 f = f := by
  rfl

theorem dyadicAvg_succ (t : G) (n : ℕ) (f : ℓ^∞(G, ℝ)) :
    dyadicAvg t (n + 1) f =
      (2⁻¹ : ℝ) • (dyadicAvg t n f + translate ((2 ^ n : ℕ) • t) (dyadicAvg t n f)) := by
  rfl

/-- Explicit formula `dyadicAvg t n f = 2^{-n} • ∑_{j=0}^{2^n-1} translate (j • t) f`
(`banach-ruzsa-v4.tex` line 243). -/
theorem dyadicAvg_eq_sum (t : G) (n : ℕ) (f : ℓ^∞(G, ℝ)) :
    dyadicAvg t n f =
      ((2 : ℝ)⁻¹ ^ n) • ∑ j ∈ Finset.range (2 ^ n), translate (j • t) f := by
  induction n with
  | zero => simp [dyadicAvg_zero]
  | succ n ih =>
    rw [dyadicAvg_succ, ih, translate_smul, translate_finset_sum]
    ext x
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_sum, Finset.sum_apply, translate_apply]
    have hsum :
        (∑ j ∈ Finset.range (2 ^ (n + 1)), f (x + j • t)) =
          (∑ j ∈ Finset.range (2 ^ n), f (x + j • t)) +
            ∑ j ∈ Finset.range (2 ^ n), f (x + (2 ^ n : ℕ) • t + j • t) := by
      rw [pow_succ', two_mul, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_nsmul, ← add_assoc]
    rw [hsum, pow_succ']
    ring

theorem IsUpperMean.map_dyadicAvg {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (t : G) (n : ℕ) (f : ℓ^∞(G, ℝ)) :
    Mbar (dyadicAvg t n f) = Mbar f := by
  induction n with
  | zero => rw [dyadicAvg_zero]
  | succ n ih =>
    rw [dyadicAvg_succ, hM.map_half_add_translate, ih]

/-- Telescoping identity for `dyadicAvg t n (f - translate t f)`. -/
private theorem dyadicAvg_sub_translate (t : G) (n : ℕ) (f : ℓ^∞(G, ℝ)) :
    dyadicAvg t n (f - translate t f) =
      ((2 : ℝ)⁻¹ ^ n) • (f - translate ((2 ^ n : ℕ) • t) f) := by
  rw [dyadicAvg_eq_sum]
  congr 1
  ext x
  simp only [lp.coeFn_sum, Finset.sum_apply, translate_apply, lp.coeFn_sub, Pi.sub_apply]
  have htel :
      (∑ j ∈ Finset.range (2 ^ n), (f (x + j • t) - f (x + j • t + t))) =
        f x - f (x + (2 ^ n : ℕ) • t) := by
    have h1 : ∀ j : ℕ, f (x + j • t) - f (x + j • t + t) =
        f (x + j • t) - f (x + (j + 1) • t) := fun j ↦ by
      rw [add_nsmul, one_nsmul, add_assoc]
    simp_rw [h1]
    rw [Finset.sum_range_sub']
    simp
  exact htel

/-- Every upper mean satisfies restricted subtractivity (d'): `Mbar (f - translate t f) = 0`. -/
theorem IsUpperMean.map_sub_translate {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (f : ℓ^∞(G, ℝ)) (t : G) :
    Mbar (f - translate t f) = 0 := by
  by_contra hne
  have hpos : 0 < |Mbar (f - translate t f)| := abs_pos.mpr hne
  have hbound : ∀ n : ℕ, |Mbar (f - translate t f)| ≤ ((2 : ℝ)⁻¹ ^ n) * (2 * ‖f‖) := fun n ↦ by
    have h1 : Mbar (f - translate t f) = Mbar (dyadicAvg t n (f - translate t f)) :=
      (hM.map_dyadicAvg t n (f - translate t f)).symm
    have h2 := hM.abs_sub_le_norm (dyadicAvg t n (f - translate t f)) 0
    rw [hM.map_zero, sub_zero, sub_zero, ← h1, dyadicAvg_sub_translate] at h2
    refine h2.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    calc
      ‖f - translate ((2 ^ n : ℕ) • t) f‖ ≤ ‖f‖ + ‖translate ((2 ^ n : ℕ) • t) f‖ :=
        norm_sub_le _ _
      _ = 2 * ‖f‖ := by rw [norm_translate, two_mul]
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) * (2 * ‖f‖)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (2 * ‖f‖)
  have hle : |Mbar (f - translate t f)| ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hbound)
  linarith

theorem IsUpperMean.map_translate_sub {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (f : ℓ^∞(G, ℝ)) (t : G) :
    Mbar (translate t f - f) = 0 := by
  have heq : translate t f - f = translate t f - translate (-t) (translate t f) := by
    ext x
    simp
  rw [heq]
  exact hM.map_sub_translate (translate t f) (-t)

/-- Adding an element `h` with `Mbar h = 0` and `Mbar (-h) = 0` leaves `Mbar g` unchanged. -/
theorem IsUpperMean.map_add_of_map_eq_zero {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (g : ℓ^∞(G, ℝ)) {h : ℓ^∞(G, ℝ)} (hh : Mbar h = 0) (hnh : Mbar (-h) = 0) :
    Mbar (g + h) = Mbar g := by
  apply le_antisymm
  · calc
      Mbar (g + h) ≤ Mbar g + Mbar h := hM.subadd g h
      _ = Mbar g := by rw [hh, add_zero]
  · calc
      Mbar g = Mbar ((g + h) + (-h)) := by rw [add_neg_cancel_right]
      _ ≤ Mbar (g + h) + Mbar (-h) := hM.subadd (g + h) (-h)
      _ = Mbar (g + h) := by rw [hnh, add_zero]

/-- Translation invariance of an upper mean (`banach-ruzsa-v4.tex` line 159). -/
theorem IsUpperMean.map_translate {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (t : G) (f : ℓ^∞(G, ℝ)) :
    Mbar (translate t f) = Mbar f := by
  have heq : translate t f = f + (translate t f - f) := by abel
  rw [heq]
  refine hM.map_add_of_map_eq_zero f (hM.map_translate_sub f t) ?_
  rw [neg_sub]
  exact hM.map_sub_translate f t

/-- **Statement 2.5** (`banach-ruzsa-v4.tex` lines 212–227):
Instead of (d) Restricted additivity, one may equivalently assume (d') Restricted subtractivity:
if `h(x) = f(x) - f(x + t)`, then `Mbar h = 0`. -/
theorem isUpperMean_iff_restricted_subtractivity {Mbar : ℓ^∞(G, ℝ) → ℝ} :
    IsUpperMean Mbar ↔
      (∀ c : ℝ, Mbar (const G c) = c) ∧
      (∀ f g : ℓ^∞(G, ℝ), (∀ x : G, f x ≤ g x) → Mbar f ≤ Mbar g) ∧
      (∀ (c : ℝ) (g : ℓ^∞(G, ℝ)), 0 ≤ c → Mbar (c • g) = c * Mbar g) ∧
      (∀ (f : ℓ^∞(G, ℝ)) (t : G), Mbar (f - translate t f) = 0) ∧
      (∀ f g : ℓ^∞(G, ℝ), Mbar (f + g) ≤ Mbar f + Mbar g) := by
  constructor
  · intro hM
    exact ⟨hM.norming, hM.mono, hM.homog, hM.map_sub_translate, hM.subadd⟩
  · rintro ⟨hnorm, hmono, hhomog, hsubtr, hsubadd⟩
    refine ⟨hnorm, hmono, hhomog, ?_, hsubadd⟩
    intro f t
    let g := f + translate t f
    let h := f - translate t f
    have hgh : (2 : ℝ) • f = g + h := by
      ext x
      change (2 : ℝ) * f x = (f x + f (x + t)) + (f x - f (x + t))
      ring
    have hg_eq : g = (2 : ℝ) • f + (-h) := by
      ext x
      change f x + f (x + t) = (2 : ℝ) * f x + -(f x - f (x + t))
      ring
    have h_zero : Mbar h = 0 := hsubtr f t
    have h_neg_zero : Mbar (-h) = 0 := by
      have heq : -h = translate t f - translate (-t) (translate t f) := by
        ext x
        simp [h]
      rw [heq]
      exact hsubtr (translate t f) (-t)
    apply le_antisymm
    · calc
        Mbar g = Mbar ((2 : ℝ) • f + (-h)) := by rw [hg_eq]
        _ ≤ Mbar ((2 : ℝ) • f) + Mbar (-h) := hsubadd ((2 : ℝ) • f) (-h)
        _ = 2 * Mbar f := by rw [hhomog 2 f (by positivity), h_neg_zero, add_zero]
    · calc
        2 * Mbar f = Mbar ((2 : ℝ) • f) := (hhomog 2 f (by positivity)).symm
        _ = Mbar (g + h) := by rw [hgh]
        _ ≤ Mbar g + Mbar h := hsubadd g h
        _ = Mbar g := by rw [h_zero, add_zero]

/-! ### Definition 2.7: Lower means and conjugate duality -/

/-- **Definition 2.7** (`banach-ruzsa-v4.tex` lines 273–280):
A functional `Munder : ℓ^∞(G, ℝ) → ℝ` is a *lower mean* if it satisfies norming (a),
monotonicity (b), homogeneity (c), restricted additivity (d), and:
* (e') Superadditivity: `Munder (f + g) ≥ Munder f + Munder g`. -/
structure IsLowerMean (Munder : ℓ^∞(G, ℝ) → ℝ) : Prop where
  norming : ∀ c : ℝ, Munder (const G c) = c
  mono : ∀ ⦃f g : ℓ^∞(G, ℝ)⦄, (∀ x : G, f x ≤ g x) → Munder f ≤ Munder g
  homog : ∀ (c : ℝ) (g : ℓ^∞(G, ℝ)), 0 ≤ c → Munder (c • g) = c * Munder g
  restricted_add : ∀ (f : ℓ^∞(G, ℝ)) (t : G), Munder (f + translate t f) = 2 * Munder f
  superadd : ∀ f g : ℓ^∞(G, ℝ), Munder f + Munder g ≤ Munder (f + g)

theorem isLowerMean_iff {Munder : ℓ^∞(G, ℝ) → ℝ} :
    IsLowerMean Munder ↔
      (∀ c : ℝ, Munder (const G c) = c) ∧
      (∀ f g : ℓ^∞(G, ℝ), (∀ x : G, f x ≤ g x) → Munder f ≤ Munder g) ∧
      (∀ (c : ℝ) (g : ℓ^∞(G, ℝ)), 0 ≤ c → Munder (c • g) = c * Munder g) ∧
      (∀ (f : ℓ^∞(G, ℝ)) (t : G), Munder (f + translate t f) = 2 * Munder f) ∧
      (∀ f g : ℓ^∞(G, ℝ), Munder f + Munder g ≤ Munder (f + g)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- An upper mean's conjugate `Munder(f) = -Mbar(-f)` is a lower mean (`banach-ruzsa-v4.tex`
lines 282–285). -/
theorem IsUpperMean.isLowerMean_conjugate {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    IsLowerMean (conjugateMean Mbar) where
  norming := fun c ↦ by
    simp [conjugateMean_apply, ← const_neg, hM.norming (-c)]
  mono := fun f g hfg ↦ by
    simp only [conjugateMean_apply, neg_le_neg_iff]
    exact hM.mono fun x ↦ neg_le_neg (hfg x)
  homog := fun c g hc ↦ by
    simp only [conjugateMean_apply, ← smul_neg, hM.homog c (-g) hc]
    ring
  restricted_add := fun f t ↦ by
    simp only [conjugateMean_apply, neg_add, ← translate_neg, hM.restricted_add (-f) t]
    ring
  superadd := fun f g ↦ by
    simp only [conjugateMean_apply, neg_add]
    linarith [hM.subadd (-f) (-g)]

/-- A lower mean's conjugate `Mbar(f) = -Munder(-f)` is an upper mean (`banach-ruzsa-v4.tex`
lines 282–285). -/
theorem IsLowerMean.isUpperMean_conjugate {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) :
    IsUpperMean (conjugateMean Munder) where
  norming := fun c ↦ by
    simp [conjugateMean_apply, ← const_neg, hM.norming (-c)]
  mono := fun f g hfg ↦ by
    simp only [conjugateMean_apply, neg_le_neg_iff]
    exact hM.mono fun x ↦ neg_le_neg (hfg x)
  homog := fun c g hc ↦ by
    simp only [conjugateMean_apply, ← smul_neg, hM.homog c (-g) hc]
    ring
  restricted_add := fun f t ↦ by
    simp only [conjugateMean_apply, neg_add, ← translate_neg, hM.restricted_add (-f) t]
    ring
  subadd := fun f g ↦ by
    simp only [conjugateMean_apply, neg_add]
    linarith [hM.superadd (-f) (-g)]

/-- Natural correspondence between upper and lower means (`banach-ruzsa-v4.tex` lines 282–285):
`Munder` is a lower mean if and only if `conjugateMean Munder` is an upper mean. -/
theorem isLowerMean_iff_isUpperMean_conjugate {Munder : ℓ^∞(G, ℝ) → ℝ} :
    IsLowerMean Munder ↔ IsUpperMean (conjugateMean Munder) :=
  ⟨IsLowerMean.isUpperMean_conjugate, fun h ↦ by
    simpa using h.isLowerMean_conjugate⟩

/-- Exercise at the end of Section 2 (`banach-ruzsa-v4.tex` line 285):
For any upper mean `Mbar` and its conjugate lower mean `Munder = conjugateMean Mbar`,
`Munder f ≤ Mbar f` for all `f : ℓ^∞(G, ℝ)`. -/
theorem IsUpperMean.conjugateMean_le {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (f : ℓ^∞(G, ℝ)) :
    conjugateMean Mbar f ≤ Mbar f := by
  have h0 : (0 : ℝ) ≤ Mbar f + Mbar (-f) := by
    calc
      (0 : ℝ) = Mbar 0 := hM.map_zero.symm
      _ = Mbar (f + (-f)) := by rw [add_neg_cancel]
      _ ≤ Mbar f + Mbar (-f) := hM.subadd f (-f)
  simp only [conjugateMean_apply]
  linarith

theorem IsLowerMean.map_translate {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder)
    (t : G) (f : ℓ^∞(G, ℝ)) :
    Munder (translate t f) = Munder f := by
  have h1 := hM.isUpperMean_conjugate.map_translate t (-f)
  simp only [conjugateMean_apply, translate_neg, neg_neg, neg_inj] at h1
  exact h1

theorem IsLowerMean.add_const {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder)
    (f : ℓ^∞(G, ℝ)) (c : ℝ) :
    Munder (f + const G c) = Munder f + c := by
  have h1 := hM.isUpperMean_conjugate.add_const (-f) (-c)
  have heq : -f + const G (-c) = -(f + const G c) := by ext x; simp; ring
  rw [heq] at h1
  simp only [conjugateMean_apply, neg_neg] at h1
  linarith

end Papers.arxiv_2511_18064
