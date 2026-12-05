module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16268.CommonFixedPoint

/-!
# Separation Examples and Counterexamples for $(f, g)$-Weak Contractions

Concrete piecewise examples and counterexamples on $(1/4, 1]$ and $(0, 1]$ separating
`IsFGWeaklyContractive`, `IsAzamShakeelContractive`, and `IsWeakContractiveMax`, formalizing
Examples 1.9, 1.10 (repaired), 2.3, and 2.5 (repaired) of Babu, Ratna Babu, and Negash
(*Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying $(f, g)$-Weakly Contractive
Condition And Invariant Approximation Results*, `arXiv:2510.16268v1`,
`D_Ratna_Babu.tex`) under standard Lean axioms.

- **Examples 1.9 & 2.3**: `Ex23Space`, `ex23T`, `ex23f`, `ex23g`, `ex23FixedPt`,
  `isFGWeaklyContractive_ex23T`, `not_isAzamShakeelContractive_ex23T`,
  `weaklyCompatible_ex23T_ex23f`, `weaklyCompatible_ex23T_ex23g`,
  `closure_range_ex23T_subset_ex23f`, `closure_range_ex23T_subset_ex23g`,
  `isComplete_closure_range_ex23T`, `ex23_unique_commonFixedPt`.
- **Example 1.10 (repaired)**: `Ex110Space`, `ex110RepairedT`, `ex110f`, `ex110g`,
  `range_ex110g_union_ex110RepairedT_subset_ex110f`, `isAzamShakeelContractive_ex110Repaired`,
  `not_isFGWeaklyContractive_ex110Repaired`.
- **Example 2.5 (repaired)**: `ex25RepairedT`, `ex25Repairedf`, `ex25Repairedg`,
  `isWeakContractiveMax_ex25Repaired`, `weaklyCompatible_ex25Repaired_f`,
  `weaklyCompatible_ex25Repaired_g`, `closure_range_ex25RepairedT_subset_f`,
  `closure_range_ex25RepairedT_subset_g`, `isComplete_closure_range_ex25RepairedT`,
  `not_isFGWeaklyContractive_ex25Repaired`, `no_commonFixedPt_ex25Repaired`,
  `exists_isWeakContractiveMax_no_commonFixedPt`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Set
open scoped Topology NNReal

section Examples19And23

private lemma isWeakContractionFun_div_two : IsWeakContractionFun (fun t : ℝ ↦ t / 2) :=
  (isWeakContractionFun_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr fun _ _ ↦ by ring

private lemma sub_sq_div_one_add {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / (1 + t) = t / (1 + t) := by
  have hne : 1 + t ≠ 0 := by linarith
  field_simp
  ring

/-- The half-open metric interval $(1/4, 1] \subseteq \mathbb{R}$. -/
abbrev Ex23Space : Type := Ioc (1 / 4 : ℝ) 1

/-- Nonemptiness of `Ex23Space`, witnessed by $1 \in (1/4, 1]$. -/
local instance instNonemptyEx23Space : Nonempty Ex23Space :=
  ⟨⟨1, mem_Ioc.mpr ⟨by norm_num, le_rfl⟩⟩⟩

private lemma isClosed_ex23Icc : IsClosed {y : Ex23Space | y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3)} :=
  isClosed_Icc.preimage continuous_subtype_val

private lemma isCompact_ex23Icc : IsCompact {y : Ex23Space | y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3)} := by
  let emb : Icc (1 / 2 : ℝ) (2 / 3) → Ex23Space :=
    fun z ↦ ⟨z.1, mem_Ioc.mpr ⟨by linarith [z.2.1], by linarith [z.2.2]⟩⟩
  have hcont : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
  have hrng : {y : Ex23Space | y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3)} = range emb := by
    ext y
    refine ⟨fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact z.2
  rw [hrng]
  exact isCompact_range hcont

/-- Piecewise map $T$ on $(1/4, 1]$: $1/2$ on $(1/4, 2/3)$ and $1 - x / 2$ on $[2/3, 1]$. -/
noncomputable def ex23T (x : Ex23Space) : Ex23Space :=
  ⟨if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩

/-- Unfolding identity for `ex23T`. -/
lemma ex23T_def (x : Ex23Space) :
    ex23T x = ⟨if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
      split_ifs <;> [norm_num [mem_Ioc];
        exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩ := by rfl

/-- Underlying real value of `ex23T x`. -/
@[simp, grind =]
lemma coe_ex23T (x : Ex23Space) :
    (ex23T x : ℝ) = if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2 := by rfl

/-- Piecewise map $f$ on $(1/4, 1]$: $1$ on $(1/4, 2/3)$ and $4/3 - x$ on $[2/3, 1]$. -/
noncomputable def ex23f (x : Ex23Space) : Ex23Space :=
  ⟨if x.1 < 2 / 3 then 1 else 4 / 3 - x.1, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩

/-- Unfolding identity for `ex23f`. -/
lemma ex23f_def (x : Ex23Space) :
    ex23f x = ⟨if x.1 < 2 / 3 then 1 else 4 / 3 - x.1, by
      split_ifs <;> [norm_num [mem_Ioc];
        exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩ := by rfl

/-- Underlying real value of `ex23f x`. -/
@[simp, grind =]
lemma coe_ex23f (x : Ex23Space) :
    (ex23f x : ℝ) = if x.1 < 2 / 3 then 1 else 4 / 3 - x.1 := by rfl

/-- Piecewise map $g$ on $(1/4, 1]$: $1/3$ on $(1/4, 2/3)$ and $4/3 - x$ on $[2/3, 1]$. -/
noncomputable def ex23g (x : Ex23Space) : Ex23Space :=
  ⟨if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩

/-- Unfolding identity for `ex23g`. -/
lemma ex23g_def (x : Ex23Space) :
    ex23g x = ⟨if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1, by
      split_ifs <;> [norm_num [mem_Ioc];
        exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩ := by rfl

/-- Underlying real value of `ex23g x`. -/
@[simp, grind =]
lemma coe_ex23g (x : Ex23Space) :
    (ex23g x : ℝ) = if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1 := by rfl

/-- Distinguished point $2/3 \in (1/4, 1]$, the common fixed point of `ex23T`, `ex23f`, `ex23g`. -/
noncomputable def ex23FixedPt : Ex23Space := ⟨2 / 3, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Unfolding identity for `ex23FixedPt`. -/
lemma ex23FixedPt_def : ex23FixedPt = ⟨2 / 3, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩ := by rfl

/-- Underlying real value of `ex23FixedPt`. -/
@[simp, grind =]
lemma coe_ex23FixedPt : (ex23FixedPt : ℝ) = 2 / 3 := by rfl

private lemma dist_real_of_le {a b : ℝ} (h : a ≤ b) : dist a b = b - a := by
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]; ring

private lemma dist_real_of_ge {a b : ℝ} (h : b ≤ a) : dist a b = a - b := by
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma ex23_fg_bound_le {x y : Ex23Space} (hxy : x.1 ≤ y.1) :
    dist (ex23T x) (ex23T y) ≤
      min (dist (ex23f x) (ex23g y) -
            dist (ex23f x) (ex23g y) ^ 2 / (1 + dist (ex23f x) (ex23g y)))
        (dist (ex23g x) (ex23f y) -
          dist (ex23g x) (ex23f y) ^ 2 / (1 + dist (ex23g x) (ex23f y))) := by
  rw [sub_sq_div_one_add dist_nonneg, sub_sq_div_one_add dist_nonneg, le_min_iff]
  rcases lt_or_ge x.1 (2 / 3) with hx | hx
  · rcases lt_or_ge y.1 (2 / 3) with hy | hy
    · simp only [Subtype.dist_eq, coe_ex23T, hx, hy, ↓reduceIte, dist_self]
      exact ⟨div_nonneg dist_nonneg (by linarith [dist_nonneg (x := (ex23f x : ℝ)) (y := ex23g y)]),
        div_nonneg dist_nonneg (by linarith [dist_nonneg (x := (ex23g x : ℝ)) (y := ex23f y)])⟩
    · have hy1 : y.1 ≤ 1 := y.2.2
      have hnhy : ¬ y.1 < 2 / 3 := not_lt.mpr hy
      simp only [Subtype.dist_eq, coe_ex23T, coe_ex23f, coe_ex23g, hx, hnhy, ↓reduceIte]
      rw [dist_real_of_le (by linarith), dist_real_of_ge (by linarith),
        dist_real_of_le (by linarith)]
      exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith,
        by rw [le_div_iff₀ (by linarith)]; nlinarith⟩
  · have hy : 2 / 3 ≤ y.1 := hx.trans hxy
    have hy1 : y.1 ≤ 1 := y.2.2
    simp only [Subtype.dist_eq, coe_ex23T, coe_ex23f, coe_ex23g,
      not_lt.mpr hx, not_lt.mpr hy, ↓reduceIte]
    rw [dist_real_of_ge (by linarith), dist_real_of_ge (by linarith)]
    have hb : 1 - x.1 / 2 - (1 - y.1 / 2) ≤
        (4 / 3 - x.1 - (4 / 3 - y.1)) / (1 + (4 / 3 - x.1 - (4 / 3 - y.1))) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    exact ⟨hb, hb⟩

/-- `ex23T` is `(ex23f, ex23g)`-weakly contractive on $(1/4, 1]$ with $\psi(t) = t^2 / (1 + t)$. -/
theorem isFGWeaklyContractive_ex23T : IsFGWeaklyContractive ex23T ex23f ex23g := by
  rw [isFGWeaklyContractive_iff]
  refine ⟨fun t ↦ t ^ 2 / (1 + t), isWeakContractionFun_sq_div_one_add, fun x y ↦ ?_⟩
  rcases le_total x.1 y.1 with hxy | hyx
  · exact ex23_fg_bound_le hxy
  · rw [dist_comm (ex23T x) (ex23T y), dist_comm (ex23f x) (ex23g y),
      dist_comm (ex23g x) (ex23f y), min_comm]
    exact ex23_fg_bound_le hyx

/-- `(ex23T, ex23f, ex23g)` is not Azam–Shakeel contractive, witnessed at $x = y = 1/2$. -/
theorem not_isAzamShakeelContractive_ex23T : ¬ IsAzamShakeelContractive ex23T ex23f ex23g := by
  rw [isAzamShakeelContractive_iff]
  rintro ⟨ψ, hψ, hdist⟩
  let half : Ex23Space := ⟨1 / 2, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩
  have h := hdist half half
  have hlt : (half : ℝ) < 2 / 3 := by norm_num [half]
  simp only [Subtype.dist_eq, coe_ex23g, coe_ex23T, hlt, ↓reduceIte,
    dist_self, hψ.map_zero, sub_zero, Real.dist_eq] at h
  norm_num at h

/-- `ex23T` and `ex23f` are weakly compatible on $(1/4, 1]$. -/
theorem weaklyCompatible_ex23T_ex23f : Function.WeaklyCompatible ex23T ex23f := by
  rw [Function.weaklyCompatible_iff]
  intro x hx
  have hval : (ex23T x : ℝ) = (ex23f x : ℝ) := congr_arg Subtype.val hx
  simp only [coe_ex23T, coe_ex23f] at hval
  have hx_eq : x = ex23FixedPt := by
    apply Subtype.ext
    rw [coe_ex23FixedPt]
    split_ifs at hval with hlt <;> linarith
  subst hx_eq
  apply Subtype.ext
  norm_num [coe_ex23FixedPt]

/-- `ex23T` and `ex23g` are weakly compatible on $(1/4, 1]$. -/
theorem weaklyCompatible_ex23T_ex23g : Function.WeaklyCompatible ex23T ex23g := by
  rw [Function.weaklyCompatible_iff]
  intro x hx
  have hval : (ex23T x : ℝ) = (ex23g x : ℝ) := congr_arg Subtype.val hx
  simp only [coe_ex23T, coe_ex23g] at hval
  have hx_eq : x = ex23FixedPt := by
    apply Subtype.ext
    rw [coe_ex23FixedPt]
    split_ifs at hval with hlt <;> linarith
  subst hx_eq
  apply Subtype.ext
  norm_num [coe_ex23FixedPt]

private lemma range_ex23T_eq :
    range ex23T = {y : Ex23Space | y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3)} := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    simp only [Set.mem_ofPred_eq, coe_ex23T, mem_Icc]
    split_ifs with hx
    · norm_num
    · exact ⟨by linarith [x.2.2], by linarith⟩
  · simp only [Set.mem_ofPred_eq, mem_Icc] at hy
    refine ⟨⟨2 - 2 * y.1, mem_Ioc.mpr ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
    have hge : ¬ (2 - 2 * y.1 : ℝ) < 2 / 3 := by linarith
    simp only [coe_ex23T, hge, ↓reduceIte]
    ring

private lemma closure_range_ex23T_eq :
    closure (range ex23T) = {z : Ex23Space | z.1 ∈ Icc (1 / 2 : ℝ) (2 / 3)} := by
  rw [range_ex23T_eq]
  exact isClosed_ex23Icc.closure_eq

/-- The closure of the range of `ex23T` is contained in the range of `ex23f`. -/
theorem closure_range_ex23T_subset_ex23f : closure (range ex23T) ⊆ range ex23f := by
  intro y hy
  have hy_mem : y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3) := by rwa [closure_range_ex23T_eq] at hy
  refine ⟨⟨4 / 3 - y.1, mem_Ioc.mpr ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩⟩,
    Subtype.ext ?_⟩
  have hge : ¬ (4 / 3 - y.1 : ℝ) < 2 / 3 := by linarith [hy_mem.2]
  simp only [coe_ex23f, hge, ↓reduceIte]
  ring

/-- The closure of the range of `ex23T` is contained in the range of `ex23g`. -/
theorem closure_range_ex23T_subset_ex23g : closure (range ex23T) ⊆ range ex23g := by
  intro y hy
  have hy_mem : y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3) := by rwa [closure_range_ex23T_eq] at hy
  refine ⟨⟨4 / 3 - y.1, mem_Ioc.mpr ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩⟩,
    Subtype.ext ?_⟩
  have hge : ¬ (4 / 3 - y.1 : ℝ) < 2 / 3 := by linarith [hy_mem.2]
  simp only [coe_ex23g, hge, ↓reduceIte]
  ring

/-- The closure of the range of `ex23T` is a complete subset of $(1/4, 1]$. -/
theorem isComplete_closure_range_ex23T : IsComplete (closure (range ex23T)) := by
  rw [range_ex23T_eq, isClosed_ex23Icc.closure_eq]
  exact isCompact_ex23Icc.isComplete

/-- `ex23FixedPt` ($2/3$) is the unique common fixed point of `ex23T`, `ex23f`, `ex23g` on
$(1/4, 1]$. -/
theorem ex23_unique_commonFixedPt :
    (ex23T ex23FixedPt = ex23FixedPt ∧
      ex23f ex23FixedPt = ex23FixedPt ∧
      ex23g ex23FixedPt = ex23FixedPt) ∧
    ∀ z : Ex23Space,
      (ex23T z = z ∧ ex23f z = z ∧ ex23g z = z) ↔ z = ex23FixedPt := by
  have hfp : ex23T ex23FixedPt = ex23FixedPt ∧
      ex23f ex23FixedPt = ex23FixedPt ∧
      ex23g ex23FixedPt = ex23FixedPt := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> norm_num [coe_ex23FixedPt]
  obtain ⟨w, hw, huniq⟩ :=
    isFGWeaklyContractive_ex23T.existsUnique_commonFixedPt
      weaklyCompatible_ex23T_ex23f weaklyCompatible_ex23T_ex23g
      closure_range_ex23T_subset_ex23f closure_range_ex23T_subset_ex23g
      isComplete_closure_range_ex23T
  have hw_eq : w = ex23FixedPt := (huniq ex23FixedPt hfp).symm
  refine ⟨hfp, fun z ↦ ⟨fun hz ↦ (huniq z hz).trans hw_eq, fun hz ↦ hz ▸ hfp⟩⟩

end Examples19And23

section Example110Repaired

/-- The half-open metric interval $(0, 1] \subseteq \mathbb{R}$. -/
abbrev Ex110Space : Type := Ioc (0 : ℝ) 1

/-- Nonemptiness of `Ex110Space`, witnessed by $1 \in (0, 1]$. -/
local instance instNonemptyEx110Space : Nonempty Ex110Space :=
  ⟨⟨1, mem_Ioc.mpr ⟨by norm_num, le_rfl⟩⟩⟩

/-- Repaired map $T$ on $(0, 1]$: $1/2$ on $(0, 2/3) \cup \{1\}$ and $1 - x / 2$ on $[2/3, 1)$. -/
noncomputable def ex110RepairedT (x : Ex110Space) : Ex110Space :=
  ⟨if x.1 < 2 / 3 then 1 / 2 else if x.1 < 1 then 1 - x.1 / 2 else 1 / 2, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith, by linarith⟩;
      norm_num [mem_Ioc]]⟩

/-- Unfolding identity for `ex110RepairedT`. -/
lemma ex110RepairedT_def (x : Ex110Space) :
    ex110RepairedT x =
      ⟨if x.1 < 2 / 3 then 1 / 2 else if x.1 < 1 then 1 - x.1 / 2 else 1 / 2, by
        split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith, by linarith⟩;
          norm_num [mem_Ioc]]⟩ := by rfl

/-- Underlying real value of `ex110RepairedT x`. -/
@[simp, grind =]
lemma coe_ex110RepairedT (x : Ex110Space) :
    (ex110RepairedT x : ℝ) =
      if x.1 < 2 / 3 then 1 / 2 else if x.1 < 1 then 1 - x.1 / 2 else 1 / 2 := by rfl

/-- Companion map $f$ on $(0, 1]$: $1/3$ on $(0, 2/3)$, $4/3 - x$ on $[2/3, 1)$, $1$ at $1$. -/
noncomputable def ex110f (x : Ex110Space) : Ex110Space :=
  ⟨if x.1 < 2 / 3 then 1 / 3 else if x.1 < 1 then 4 / 3 - x.1 else 1, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith, by linarith⟩;
      norm_num [mem_Ioc]]⟩

/-- Unfolding identity for `ex110f`. -/
lemma ex110f_def (x : Ex110Space) :
    ex110f x = ⟨if x.1 < 2 / 3 then 1 / 3 else if x.1 < 1 then 4 / 3 - x.1 else 1, by
      split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith, by linarith⟩;
        norm_num [mem_Ioc]]⟩ := by rfl

/-- Underlying real value of `ex110f x`. -/
@[simp, grind =]
lemma coe_ex110f (x : Ex110Space) :
    (ex110f x : ℝ) =
      if x.1 < 2 / 3 then 1 / 3 else if x.1 < 1 then 4 / 3 - x.1 else 1 := by rfl

/-- Companion map $g$ on $(0, 1]$: $1/2$ on $(0, 2/3)$ and $1 - x / 2$ on $[2/3, 1]$. -/
noncomputable def ex110g (x : Ex110Space) : Ex110Space :=
  ⟨if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩

/-- Unfolding identity for `ex110g`. -/
lemma ex110g_def (x : Ex110Space) :
    ex110g x = ⟨if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
      split_ifs <;> [norm_num [mem_Ioc];
        exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩ := by rfl

/-- Underlying real value of `ex110g x`. -/
@[simp, grind =]
lemma coe_ex110g (x : Ex110Space) :
    (ex110g x : ℝ) = if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2 := by rfl

private lemma ex110RepairedT_eq_ex110g (x : Ex110Space) : ex110RepairedT x = ex110g x := by
  apply Subtype.ext
  simp only [coe_ex110RepairedT, coe_ex110g]
  split_ifs with h1 h2 <;> [rfl; rfl; linarith [x.2.2]]

/-- On $(0, 1]$, `range ex110g ∪ range ex110RepairedT ⊆ range ex110f`. -/
theorem range_ex110g_union_ex110RepairedT_subset_ex110f :
    range ex110g ∪ range ex110RepairedT ⊆ range ex110f := by
  have hsub : range ex110g ⊆ range ex110f := by
    rintro _ ⟨x, rfl⟩
    rcases lt_or_ge x.1 (2 / 3) with hx | hx
    · refine ⟨⟨5 / 6, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩, Subtype.ext ?_⟩
      simp only [coe_ex110f, coe_ex110g, hx, ↓reduceIte]
      norm_num
    · have hx1 : x.1 ≤ 1 := x.2.2
      refine ⟨⟨1 / 3 + x.1 / 2, mem_Ioc.mpr ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
      have hnot_lt : ¬ (1 / 3 + x.1 / 2 : ℝ) < 2 / 3 := by linarith
      have hlt1 : (1 / 3 + x.1 / 2 : ℝ) < 1 := by linarith
      simp only [coe_ex110f, coe_ex110g, hnot_lt, hlt1, not_lt.mpr hx, ↓reduceIte]
      ring
  refine union_subset hsub ?_
  rintro _ ⟨x, rfl⟩
  rw [ex110RepairedT_eq_ex110g]
  exact hsub ⟨x, rfl⟩

private lemma ex110_azam_bound_le {x y : Ex110Space} (hxy : x.1 ≤ y.1) :
    dist (ex110g x) (ex110g y) ≤ dist (ex110f x) (ex110f y) / 2 := by
  rcases lt_or_ge x.1 (2 / 3) with hx | hx
  · rcases lt_or_ge y.1 (2 / 3) with hy | hy
    · simp only [Subtype.dist_eq, coe_ex110g, hx, hy, ↓reduceIte, dist_self]
      positivity
    · rcases lt_or_eq_of_le y.2.2 with hy1 | hy1
      · simp only [Subtype.dist_eq, coe_ex110g, coe_ex110f, hx, not_lt.mpr hy, hy1, ↓reduceIte]
        rw [dist_real_of_le (by linarith), dist_real_of_le (by linarith)]
        linarith
      · have hg : dist (ex110g x) (ex110g y) = 0 := by
          simp only [Subtype.dist_eq, coe_ex110g, hx, hy1, ↓reduceIte, Real.dist_eq]
          norm_num
        rw [hg]
        positivity
  · have hy : 2 / 3 ≤ y.1 := hx.trans hxy
    rcases lt_or_eq_of_le x.2.2 with hx1 | hx1
    · rcases lt_or_eq_of_le y.2.2 with hy1 | hy1
      · simp only [Subtype.dist_eq, coe_ex110g, coe_ex110f, not_lt.mpr hx, not_lt.mpr hy,
          hx1, hy1, ↓reduceIte]
        rw [dist_real_of_ge (by linarith), dist_real_of_ge (by linarith)]
        linarith
      · have hnot_hy1 : ¬ y.1 < 1 := by linarith
        simp only [Subtype.dist_eq, coe_ex110g, coe_ex110f, not_lt.mpr hx, not_lt.mpr hy,
          hx1, hnot_hy1, ↓reduceIte]
        rw [hy1, dist_real_of_ge (by linarith), dist_real_of_le (by linarith)]
        linarith
    · have hy1 : y.1 = 1 := by linarith [y.2.2]
      have hxy_eq : x = y := Subtype.ext (hx1.trans hy1.symm)
      subst hxy_eq
      simp only [dist_self, zero_div, le_rfl]

/-- `(ex110RepairedT, ex110f, ex110g)` satisfies `IsAzamShakeelContractive` with $\psi(t) = t/2$. -/
theorem isAzamShakeelContractive_ex110Repaired :
    IsAzamShakeelContractive ex110RepairedT ex110f ex110g := by
  rw [isAzamShakeelContractive_iff]
  refine ⟨fun t ↦ t / 2, isWeakContractionFun_div_two, fun x y ↦ ?_⟩
  rw [ex110RepairedT_eq_ex110g,
    show dist (ex110f x) (ex110f y) - dist (ex110f x) (ex110f y) / 2 =
      dist (ex110f x) (ex110f y) / 2 by ring]
  rcases le_total x.1 y.1 with hxy | hyx
  · exact ex110_azam_bound_le hxy
  · rw [dist_comm (ex110g x) (ex110g y), dist_comm (ex110f x) (ex110f y)]
    exact ex110_azam_bound_le hyx

/-- `ex110RepairedT` is not `(ex110f, ex110g)`-weakly contractive, witnessed at $2/3, 5/6$. -/
theorem not_isFGWeaklyContractive_ex110Repaired :
    ¬ IsFGWeaklyContractive ex110RepairedT ex110f ex110g := by
  rw [isFGWeaklyContractive_iff]
  rintro ⟨ψ, hψ, hdist⟩
  let x : Ex110Space := ⟨2 / 3, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩
  let y : Ex110Space := ⟨5 / 6, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hle := (hdist x y).trans (min_le_left _ _)
  have hT : dist (ex110RepairedT x) (ex110RepairedT y) = 1 / 12 := by
    simp only [Subtype.dist_eq, coe_ex110RepairedT, Real.dist_eq, x, y]
    norm_num
  have hfg : dist (ex110f x) (ex110g y) = 1 / 12 := by
    simp only [Subtype.dist_eq, coe_ex110f, coe_ex110g, Real.dist_eq, x, y]
    norm_num
  rw [hT, hfg] at hle
  linarith [hψ.map_pos (by norm_num : (0 : ℝ) < 1 / 12)]

end Example110Repaired

section Example25Repaired

/-- Repaired map $T$ on $(1/4, 1]$: $1/2$ on $(1/4, 2/3]$ and $1 - x / 2$ on $(2/3, 1]$. -/
noncomputable def ex25RepairedT (x : Ex23Space) : Ex23Space :=
  ⟨if x.1 ≤ 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩

/-- Unfolding identity for `ex25RepairedT`. -/
lemma ex25RepairedT_def (x : Ex23Space) :
    ex25RepairedT x = ⟨if x.1 ≤ 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
      split_ifs <;> [norm_num [mem_Ioc];
        exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩ := by rfl

/-- Underlying real value of `ex25RepairedT x`. -/
@[simp, grind =]
lemma coe_ex25RepairedT (x : Ex23Space) :
    (ex25RepairedT x : ℝ) = if x.1 ≤ 2 / 3 then 1 / 2 else 1 - x.1 / 2 := by rfl

/-- Repaired map $f$ on $(1/4, 1]$: $2/3$ at $1/2$, $1$ on $(1/4, 2/3] \setminus \{1/2\}$,
and $4/3 - x$ on $(2/3, 1]$. -/
noncomputable def ex25Repairedf (x : Ex23Space) : Ex23Space :=
  ⟨if x.1 = 1 / 2 then 2 / 3 else if x.1 ≤ 2 / 3 then 1 else 4 / 3 - x.1, by
    split_ifs <;> [norm_num [mem_Ioc]; norm_num [mem_Ioc];
      exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩

/-- Unfolding identity for `ex25Repairedf`. -/
lemma ex25Repairedf_def (x : Ex23Space) :
    ex25Repairedf x =
      ⟨if x.1 = 1 / 2 then 2 / 3 else if x.1 ≤ 2 / 3 then 1 else 4 / 3 - x.1, by
        split_ifs <;> [norm_num [mem_Ioc]; norm_num [mem_Ioc];
          exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩ := by rfl

/-- Underlying real value of `ex25Repairedf x`. -/
@[simp, grind =]
lemma coe_ex25Repairedf (x : Ex23Space) :
    (ex25Repairedf x : ℝ) =
      if x.1 = 1 / 2 then 2 / 3 else if x.1 ≤ 2 / 3 then 1 else 4 / 3 - x.1 := by rfl

/-- Repaired map $g$ on $(1/4, 1]$: $1/3$ on $(1/4, 2/3)$ and $4/3 - x$ on $[2/3, 1]$. -/
noncomputable def ex25Repairedg (x : Ex23Space) : Ex23Space :=
  ⟨if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1, by
    split_ifs <;> [norm_num [mem_Ioc]; exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩

/-- Unfolding identity for `ex25Repairedg`. -/
lemma ex25Repairedg_def (x : Ex23Space) :
    ex25Repairedg x = ⟨if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1, by
      split_ifs <;> [norm_num [mem_Ioc];
        exact mem_Ioc.mpr ⟨by linarith [x.2.2], by linarith⟩]⟩ := by rfl

/-- Underlying real value of `ex25Repairedg x`. -/
@[simp, grind =]
lemma coe_ex25Repairedg (x : Ex23Space) :
    (ex25Repairedg x : ℝ) = if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1 := by rfl

private lemma ex25_max_bound_le {x y : Ex23Space} (hxy : x.1 ≤ y.1) :
    dist (ex25RepairedT x) (ex25RepairedT y) ≤
      max (dist (ex25Repairedf x) (ex25Repairedg y) / 2)
        (dist (ex25Repairedg x) (ex25Repairedf y) / 2) := by
  rcases le_or_gt y.1 (2 / 3) with hy | hy
  · simp only [Subtype.dist_eq, coe_ex25RepairedT, hxy.trans hy, hy, ↓reduceIte, dist_self]
    exact le_trans (by positivity) (le_max_left _ _)
  · have hy1 : y.1 ≤ 1 := y.2.2
    have hnot_hy_le : ¬ y.1 ≤ 2 / 3 := not_le.mpr hy
    have hnot_hy_lt : ¬ y.1 < 2 / 3 := not_lt.mpr hy.le
    have hy_ne : y.1 ≠ 1 / 2 := by linarith
    rcases le_or_gt x.1 (2 / 3) with hx | hx
    · rcases lt_or_eq_of_le hx with hx_lt | hx_eq
      · refine le_trans ?_ (le_max_right _ _)
        simp only [Subtype.dist_eq, coe_ex25RepairedT, coe_ex25Repairedg, coe_ex25Repairedf,
          hx, hx_lt, hy_ne, hnot_hy_le, ↓reduceIte]
        rw [dist_real_of_le (by linarith), dist_real_of_le (by linarith)]
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        have hx_ne : x.1 ≠ 1 / 2 := by linarith
        simp only [Subtype.dist_eq, coe_ex25RepairedT, coe_ex25Repairedf, coe_ex25Repairedg,
          hx_ne, hx, hnot_hy_le, hnot_hy_lt, ↓reduceIte]
        rw [dist_real_of_le (by linarith), dist_real_of_ge (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have hnot_hx_le : ¬ x.1 ≤ 2 / 3 := not_le.mpr hx
      have hx_ne : x.1 ≠ 1 / 2 := by linarith
      simp only [Subtype.dist_eq, coe_ex25RepairedT, coe_ex25Repairedf, coe_ex25Repairedg,
        hx_ne, hnot_hx_le, hnot_hy_le, hnot_hy_lt, ↓reduceIte]
      rw [dist_real_of_ge (by linarith), dist_real_of_ge (by linarith)]
      linarith

/-- `(ex25RepairedT, ex25Repairedf, ex25Repairedg)` satisfies `IsWeakContractiveMax` with
$\psi(t) = t / 2$. -/
theorem isWeakContractiveMax_ex25Repaired :
    IsWeakContractiveMax ex25RepairedT ex25Repairedf ex25Repairedg := by
  rw [isWeakContractiveMax_iff]
  refine ⟨fun t ↦ t / 2, isWeakContractionFun_div_two, fun x y ↦ ?_⟩
  have hsub : ∀ d : ℝ, d - d / 2 = d / 2 := fun d ↦ by ring
  rw [hsub, hsub]
  rcases le_total x.1 y.1 with hxy | hyx
  · exact ex25_max_bound_le hxy
  · rw [dist_comm (ex25RepairedT x) (ex25RepairedT y),
      dist_comm (ex25Repairedf x) (ex25Repairedg y),
      dist_comm (ex25Repairedg x) (ex25Repairedf y), max_comm]
    exact ex25_max_bound_le hyx

/-- `ex25RepairedT` and `ex25Repairedf` are weakly compatible on $(1/4, 1]$. -/
theorem weaklyCompatible_ex25Repaired_f :
    Function.WeaklyCompatible ex25RepairedT ex25Repairedf := by
  rw [Function.weaklyCompatible_iff]
  intro x hx
  have hval : (ex25RepairedT x : ℝ) = (ex25Repairedf x : ℝ) := congr_arg Subtype.val hx
  simp only [coe_ex25RepairedT, coe_ex25Repairedf] at hval
  exfalso
  split_ifs at hval <;> linarith

/-- `ex25RepairedT` and `ex25Repairedg` are weakly compatible on $(1/4, 1]$. -/
theorem weaklyCompatible_ex25Repaired_g :
    Function.WeaklyCompatible ex25RepairedT ex25Repairedg := by
  rw [Function.weaklyCompatible_iff]
  intro x hx
  have hval : (ex25RepairedT x : ℝ) = (ex25Repairedg x : ℝ) := congr_arg Subtype.val hx
  simp only [coe_ex25RepairedT, coe_ex25Repairedg] at hval
  exfalso
  split_ifs at hval <;> linarith

private lemma closure_range_ex25RepairedT_subset_Icc :
    closure (range ex25RepairedT) ⊆ {y : Ex23Space | y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3)} := by
  refine closure_minimal ?_ isClosed_ex23Icc
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_ofPred_eq, coe_ex25RepairedT, mem_Icc]
  split_ifs with hx
  · norm_num
  · exact ⟨by linarith [x.2.2], by linarith⟩

/-- The closure of the range of `ex25RepairedT` is contained in the range of `ex25Repairedf`. -/
theorem closure_range_ex25RepairedT_subset_f :
    closure (range ex25RepairedT) ⊆ range ex25Repairedf := by
  intro y hy
  have hy_mem : y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3) := closure_range_ex25RepairedT_subset_Icc hy
  rcases lt_or_eq_of_le hy_mem.2 with hy_lt | hy_eq
  · refine ⟨⟨4 / 3 - y.1, mem_Ioc.mpr ⟨by linarith, by linarith [hy_mem.1]⟩⟩, Subtype.ext ?_⟩
    have hne : (4 / 3 - y.1 : ℝ) ≠ 1 / 2 := by linarith
    have hnot_le : ¬ (4 / 3 - y.1 : ℝ) ≤ 2 / 3 := by linarith
    simp only [coe_ex25Repairedf, hne, hnot_le, ↓reduceIte]
    ring
  · refine ⟨⟨1 / 2, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩, Subtype.ext ?_⟩
    simp only [coe_ex25Repairedf, ↓reduceIte, hy_eq]

/-- The closure of the range of `ex25RepairedT` is contained in the range of `ex25Repairedg`. -/
theorem closure_range_ex25RepairedT_subset_g :
    closure (range ex25RepairedT) ⊆ range ex25Repairedg := by
  intro y hy
  have hy_mem : y.1 ∈ Icc (1 / 2 : ℝ) (2 / 3) := closure_range_ex25RepairedT_subset_Icc hy
  refine ⟨⟨4 / 3 - y.1, mem_Ioc.mpr ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩⟩,
    Subtype.ext ?_⟩
  have hnot_lt : ¬ (4 / 3 - y.1 : ℝ) < 2 / 3 := by linarith [hy_mem.2]
  simp only [coe_ex25Repairedg, hnot_lt, ↓reduceIte]
  ring

/-- The closure of the range of `ex25RepairedT` is a complete subset of $(1/4, 1]$. -/
theorem isComplete_closure_range_ex25RepairedT : IsComplete (closure (range ex25RepairedT)) :=
  (isCompact_ex23Icc.of_isClosed_subset isClosed_closure
    closure_range_ex25RepairedT_subset_Icc).isComplete

/-- `ex25RepairedT` is not `(ex25Repairedf, ex25Repairedg)`-weakly contractive, at $3/4, 2/3$. -/
theorem not_isFGWeaklyContractive_ex25Repaired :
    ¬ IsFGWeaklyContractive ex25RepairedT ex25Repairedf ex25Repairedg := by
  intro h
  let x : Ex23Space := ⟨3 / 4, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩
  let y : Ex23Space := ⟨2 / 3, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hle := h.dist_le_left x y
  simp only [Subtype.dist_eq, coe_ex25RepairedT, coe_ex25Repairedf, coe_ex25Repairedg,
    Real.dist_eq, x, y] at hle
  norm_num at hle

/-- `(ex25RepairedT, ex25Repairedf, ex25Repairedg)` has no common fixed point in $(1/4, 1]$. -/
theorem no_commonFixedPt_ex25Repaired :
    ¬ ∃ z : Ex23Space, ex25RepairedT z = z ∧ ex25Repairedf z = z ∧ ex25Repairedg z = z := by
  rintro ⟨z, hTz, hfz, _⟩
  have hvalT : (ex25RepairedT z : ℝ) = z.1 := congr_arg Subtype.val hTz
  have hvalf : (ex25Repairedf z : ℝ) = z.1 := congr_arg Subtype.val hfz
  simp only [coe_ex25RepairedT] at hvalT
  simp only [coe_ex25Repairedf] at hvalf
  split_ifs at hvalT hvalf <;> linarith

/-- Replacing $\min$ with $\max$ in `IsFGWeaklyContractive` does not preserve common fixed points,
even when weak compatibility, closure range inclusions, and closure completeness all hold. -/
theorem exists_isWeakContractiveMax_no_commonFixedPt :
    ∃ (X : Type) (m : MetricSpace X) (T f g : X → X),
      Nonempty X ∧
      @IsWeakContractiveMax X m.toPseudoMetricSpace T f g ∧
      Function.WeaklyCompatible T f ∧
      Function.WeaklyCompatible T g ∧
      @closure X m.toUniformSpace.toTopologicalSpace (range T) ⊆ range f ∧
      @closure X m.toUniformSpace.toTopologicalSpace (range T) ⊆ range g ∧
      @IsComplete X m.toUniformSpace
        (@closure X m.toUniformSpace.toTopologicalSpace (range T)) ∧
      ¬ ∃ z : X, T z = z ∧ f z = z ∧ g z = z :=
  ⟨Ex23Space, inferInstance, ex25RepairedT, ex25Repairedf, ex25Repairedg,
    instNonemptyEx23Space, isWeakContractiveMax_ex25Repaired, weaklyCompatible_ex25Repaired_f,
    weaklyCompatible_ex25Repaired_g, closure_range_ex25RepairedT_subset_f,
    closure_range_ex25RepairedT_subset_g, isComplete_closure_range_ex25RepairedT,
    no_commonFixedPt_ex25Repaired⟩

end Example25Repaired

end Papers.arxiv_2510_16268
