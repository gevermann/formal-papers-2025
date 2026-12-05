module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Sin'ya, Takao Yuyama,
   "Measure-Theoretic Aspects of Star-Free and Group Languages", arXiv:2506.14134,
   https://arxiv.org/abs/2506.14134. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14134.Measurability
import Mathlib.Algebra.Opposites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measuring Power of Star-Free Languages and Probabilistic Independence (arXiv:2506.14134)

This module formalizes Sections 3 and 4 of Sin'ya and Yuyama,
*Measure-Theoretic Aspects of Star-Free and Group Languages* (`arXiv:2506.14134`):

- Inclusion `GD_A ⊆ SF_A` (proved via finite aperiodic prefix/suffix monoids).
- **Lemma 3.2 (`lem:zeroone`)**: every null or co-null regular language is `GD`-measurable.
- **Lemma 3.3 (`lem:fiberinner`)**: Boolean-closed `C`-measurability from inner convergence of
  fibers of a finite monoid morphism.
- **Lemma 3.4 (`lem:kernelHtrivial`)**: a regular language whose syntactic kernel is `H`-trivial
  is `GD`-measurable.
- **Theorem 3.1 (`thm:sf`)**: `Ext(SF_A) = Ext(GD_A)`.
- **Theorem 3.5 (`thm:algsf`)**: a regular language is `GD`-measurable iff the kernel of its
  syntactic monoid is `H`-trivial.
- **Lemma 4.2 (`lem:ind`)**: probabilistic independence `δ(uA*v ∩ K) = δ(uA*v) · δ(K)` for any
  group language `K`.
- **Theorem 4.1 (`thm:ind`)**: probabilistic independence `δ(L ∩ K) = δ(L) · δ(K)` for any
  star-free language `L` and group language `K`.
-/

public section

namespace Papers.arxiv_2506_14134

open Filter Topology

/-! ### 1. Inclusion `GD_A ⊆ SF_A` and Boolean closure -/

/-- The class `GD_A` is Boolean-closed. -/
theorem generalisedDefinite_isBoolClosed (α : Type) : IsBoolClosed (generalisedDefinite α) := by
  have h : generalisedDefinite α =
      boolClosure {K : Language α | ∃ w : List α, K = ({w} : Language α) * ⊤ ∨ K = ⊤ * {w}} :=
    Set.ext fun _ ↦ mem_generalisedDefinite_iff_boolClosure
  rw [h]
  exact boolClosure_isBoolClosed _

private theorem mem_starFree_of_recognizes {α : Type} {M : Type*} [Monoid M] [Finite M]
    {L : Language α} (htriv : IsHTrivial M) (hrec : Recognizes M L) : L ∈ starFree α := by
  rw [mem_starFree_iff_syntacticMonoid]
  have hfin : Finite L.SyntacticMonoid :=
    (Language.IsRegular.iff_finite_syntacticMonoid L).mp (isRegular_of_recognizes hrec)
  exact ⟨hfin, isHTrivial_of_divides (recognizes_iff_syntacticMonoid_divides.mp hrec) htriv⟩

/-- The class `SF_A` is Boolean-closed. -/
theorem starFree_isBoolClosed (α : Type) : IsBoolClosed (starFree α) := by
  rw [isBoolClosed_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine mem_starFree_of_recognizes (M := Unit) ?_ (recognizes_iff.mpr ⟨1, ∅, rfl⟩)
    rw [isHTrivial_iff]
    intro x y _
    exact Subsingleton.elim x y
  · intro L hL
    obtain ⟨hfin, htriv⟩ := mem_starFree_iff_syntacticMonoid.mp hL
    have hrec : Recognizes L.SyntacticMonoid L :=
      recognizes_iff.mpr ⟨L.homSyntacticMonoid,
        (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L, syntacticMonoid_recognizes L⟩
    exact mem_starFree_of_recognizes htriv (recognizes_compl hrec)
  · intro L₁ hL₁ L₂ hL₂
    obtain ⟨hfin₁, htriv₁⟩ := mem_starFree_iff_syntacticMonoid.mp hL₁
    obtain ⟨hfin₂, htriv₂⟩ := mem_starFree_iff_syntacticMonoid.mp hL₂
    have hrec₁ : Recognizes L₁.SyntacticMonoid L₁ :=
      recognizes_iff.mpr ⟨L₁.homSyntacticMonoid,
        (L₁.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₁, syntacticMonoid_recognizes L₁⟩
    have hrec₂ : Recognizes L₂.SyntacticMonoid L₂ :=
      recognizes_iff.mpr ⟨L₂.homSyntacticMonoid,
        (L₂.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₂, syntacticMonoid_recognizes L₂⟩
    have hap₁ : IsAperiodic L₁.SyntacticMonoid := isAperiodic_iff_isHTrivial.mpr htriv₁
    have hap₂ : IsAperiodic L₂.SyntacticMonoid := isAperiodic_iff_isHTrivial.mpr htriv₂
    exact mem_starFree_of_recognizes (isAperiodic_iff_isHTrivial.mp (isAperiodic_prod hap₁ hap₂))
      (recognizes_add hrec₁ hrec₂)

private structure PrefMonoid (α : Type) (k : ℕ) where
  val : List α
  len_le : val.length ≤ k

private theorem PrefMonoid.ext {α : Type} {k : ℕ} {x y : PrefMonoid α k} (h : x.val = y.val) :
    x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem list_take_append_take_left {α : Type} (k : ℕ) (a b c : List α) :
    ((a ++ b).take k ++ c).take k = (a ++ b ++ c).take k := by
  by_cases h : k ≤ (a ++ b).length
  · have hlen : ((a ++ b).take k).length = k := by
      rw [List.length_take, Nat.min_eq_left h]
    rw [List.take_append, hlen, Nat.sub_self, List.take_zero, List.append_nil, List.take_take,
      Nat.min_self, List.take_append_of_le_length h]
  · push Not at h
    rw [List.take_of_length_le h.le]

private theorem list_take_append_take_right {α : Type} (k : ℕ) (a b c : List α) :
    (a ++ (b ++ c).take k).take k = (a ++ (b ++ c)).take k := by
  conv_lhs => rw [List.take_append]
  conv_rhs => rw [List.take_append]
  rw [List.take_take, Nat.min_eq_left (Nat.sub_le k a.length)]

private local instance instMonoidPrefMonoid (α : Type) (k : ℕ) : Monoid (PrefMonoid α k) where
  one := ⟨[], Nat.zero_le k⟩
  mul x y := ⟨(x.val ++ y.val).take k, List.length_take_le k _⟩
  one_mul x := PrefMonoid.ext (by
    change ([] ++ x.val).take k = x.val
    rw [List.nil_append, List.take_of_length_le x.len_le])
  mul_one x := PrefMonoid.ext (by
    change (x.val ++ []).take k = x.val
    rw [List.append_nil, List.take_of_length_le x.len_le])
  mul_assoc x y z := PrefMonoid.ext (by
    change ((x.val ++ y.val).take k ++ z.val).take k =
      (x.val ++ (y.val ++ z.val).take k).take k
    rw [list_take_append_take_left, list_take_append_take_right, List.append_assoc])

private theorem prefMonoid_finite (α : Type) [Finite α] (k : ℕ) : Finite (PrefMonoid α k) := by
  let f : PrefMonoid α k → (Fin k → Option α) := fun x i ↦ x.val[i.1]?
  refine Finite.of_injective f fun x y hxy ↦ PrefMonoid.ext ?_
  apply List.ext_getElem?
  intro n
  by_cases hn : n < k
  · exact congrFun hxy ⟨n, hn⟩
  · push Not at hn
    rw [List.getElem?_eq_none (le_trans x.len_le hn), List.getElem?_eq_none (le_trans y.len_le hn)]

private theorem prefMonoid_pow_succ_eq {α : Type} {k : ℕ} (x : PrefMonoid α k) :
    x ^ (k + 1) = x ^ k := by
  cases hx : x.val with
  | nil =>
    have hx1 : x = 1 := PrefMonoid.ext hx
    rw [hx1, one_pow, one_pow]
  | cons a t =>
    have hpos : 0 < x.val.length := by simp [hx]
    have hlen_ge : ∀ m : ℕ, min m k ≤ (x ^ m).val.length := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        change min (m + 1) k ≤ (((x ^ m).val ++ x.val).take k).length
        rw [List.length_take, List.length_append]
        omega
    have hlen_eq : (x ^ k).val.length = k := le_antisymm (x ^ k).len_le (by simpa using hlen_ge k)
    rw [pow_succ]
    apply PrefMonoid.ext
    change ((x ^ k).val ++ x.val).take k = (x ^ k).val
    rw [List.take_append, hlen_eq, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (le_of_eq hlen_eq)]

private theorem prefixLang_mem_starFree {α : Type} [Finite α] (w : List α) :
    (({w} : Language α) * ⊤) ∈ starFree α := by
  have _ : Finite (PrefMonoid α w.length) := prefMonoid_finite α w.length
  have hap : IsAperiodic (PrefMonoid α w.length) :=
    isAperiodic_iff_exists_pow_eq_succ.mpr fun x ↦ ⟨w.length, prefMonoid_pow_succ_eq x⟩
  let η : FreeMonoid α →* PrefMonoid α w.length :=
    FreeMonoid.lift fun a ↦ ⟨[a].take w.length, List.length_take_le _ _⟩
  have hval : ∀ x : List α, (η (FreeMonoid.ofList x)).val = x.take w.length := by
    intro x
    induction x with
    | nil =>
      simp only [FreeMonoid.ofList_nil, map_one, List.take_nil]
      rfl
    | cons a t ih =>
      have hcons : FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t := rfl
      rw [hcons, map_mul]
      change (([a].take w.length) ++ (η (FreeMonoid.ofList t)).val).take w.length =
        (a :: t).take w.length
      rw [ih]
      have h1 : ([a].take w.length ++ t.take w.length).take w.length =
          (([a] ++ t.take w.length).take w.length) := by
        simpa using list_take_append_take_left w.length [a] [] (t.take w.length)
      have h2 : ([a] ++ t.take w.length).take w.length = ([a] ++ t).take w.length := by
        simpa using list_take_append_take_right w.length [a] t []
      rw [h1, h2]
      rfl
  refine mem_starFree_of_recognizes (M := PrefMonoid α w.length)
    (isAperiodic_iff_isHTrivial.mp hap) ?_
  rw [recognizes_iff]
  refine ⟨η, {⟨w, le_rfl⟩}, ?_⟩
  apply Language.ext
  intro x
  rw [mem_prefixLang]
  change η (FreeMonoid.ofList x) = ⟨w, le_rfl⟩ ↔ w <+: x
  constructor
  · intro h
    have htake : x.take w.length = w := by
      have := congrArg PrefMonoid.val h
      rwa [hval x] at this
    refine ⟨x.drop w.length, ?_⟩
    have h1 := List.take_append_drop w.length x
    rwa [htake] at h1
  · rintro ⟨r, rfl⟩
    apply PrefMonoid.ext
    rw [hval (w ++ r), List.take_left]

private theorem suffixLang_mem_starFree {α : Type} [Finite α] (w : List α) :
    ((⊤ : Language α) * {w}) ∈ starFree α := by
  have _ : Finite (PrefMonoid α w.length) := prefMonoid_finite α w.length
  have _ : Finite (PrefMonoid α w.length)ᵐᵒᵖ :=
    Finite.of_equiv (PrefMonoid α w.length) MulOpposite.opEquiv
  have hap : IsAperiodic (PrefMonoid α w.length)ᵐᵒᵖ := by
    rw [isAperiodic_iff_exists_pow_eq_succ]
    intro x
    refine ⟨w.length, ?_⟩
    rw [← MulOpposite.op_unop x, ← MulOpposite.op_pow, ← MulOpposite.op_pow,
      prefMonoid_pow_succ_eq x.unop]
  let η : FreeMonoid α →* (PrefMonoid α w.length)ᵐᵒᵖ :=
    FreeMonoid.lift fun a ↦ MulOpposite.op ⟨[a].take w.length, List.length_take_le _ _⟩
  have hval : ∀ x : List α, (η (FreeMonoid.ofList x)).unop.val = x.reverse.take w.length := by
    intro x
    induction x using List.reverseRecOn with
    | nil =>
      simp only [FreeMonoid.ofList_nil, map_one, List.reverse_nil, List.take_nil]
      rfl
    | append_singleton t a ih =>
      rw [FreeMonoid.ofList_append, map_mul, MulOpposite.unop_mul]
      change (([a].take w.length) ++ (η (FreeMonoid.ofList t)).unop.val).take w.length =
        (t ++ [a]).reverse.take w.length
      rw [ih, List.reverse_append, List.reverse_singleton]
      have h1 : ([a].take w.length ++ t.reverse.take w.length).take w.length =
          ([a] ++ t.reverse.take w.length).take w.length := by
        simpa using list_take_append_take_left w.length [a] [] (t.reverse.take w.length)
      have h2 : ([a] ++ t.reverse.take w.length).take w.length =
          ([a] ++ t.reverse).take w.length := by
        simpa using list_take_append_take_right w.length [a] t.reverse []
      rw [h1, h2]
  refine mem_starFree_of_recognizes (M := (PrefMonoid α w.length)ᵐᵒᵖ)
    (isAperiodic_iff_isHTrivial.mp hap) ?_
  rw [recognizes_iff]
  refine ⟨η, {MulOpposite.op ⟨w.reverse, by simp⟩}, ?_⟩
  apply Language.ext
  intro x
  rw [mem_suffixLang]
  change η (FreeMonoid.ofList x) = MulOpposite.op ⟨w.reverse, by simp⟩ ↔ w <:+ x
  constructor
  · intro h
    have htake : x.reverse.take w.length = w.reverse := by
      have := congrArg (fun z : (PrefMonoid α w.length)ᵐᵒᵖ ↦ z.unop.val) h
      rwa [hval x] at this
    have hpref : w.reverse <+: x.reverse :=
      ⟨x.reverse.drop w.length, by rw [← htake, List.take_append_drop]⟩
    rwa [List.reverse_prefix] at hpref
  · intro hsuff
    have hpref : w.reverse <+: x.reverse := List.reverse_prefix.mpr hsuff
    obtain ⟨r, hr⟩ := hpref
    apply MulOpposite.unop_injective
    apply PrefMonoid.ext
    rw [hval x, ← hr, MulOpposite.unop_op]
    simp [List.length_reverse]

/-- Every generalised definite language over a finite alphabet is star-free: `GD_A ⊆ SF_A`. -/
theorem generalisedDefinite_subset_starFree {α : Type} [Finite α] :
    generalisedDefinite α ⊆ starFree α := by
  have h : generalisedDefinite α =
      boolClosure {K : Language α | ∃ w : List α, K = ({w} : Language α) * ⊤ ∨ K = ⊤ * {w}} :=
    Set.ext fun _ ↦ mem_generalisedDefinite_iff_boolClosure
  rw [h]
  refine boolClosure_subset ?_ (starFree_isBoolClosed α)
  rintro L ⟨w, rfl | rfl⟩
  · exact prefixLang_mem_starFree w
  · exact suffixLang_mem_starFree w

/-- Every generalised definite language over a finite alphabet is regular. -/
theorem isRegular_of_mem_generalisedDefinite {α : Type} [Finite α] {L : Language α}
    (hL : L ∈ generalisedDefinite α) : L.IsRegular :=
  isRegular_of_mem_starFree (generalisedDefinite_subset_starFree hL)

/-! ### 2. Lemmas 3.2 (`lem:zeroone`), 3.3 (`lem:fiberinner`), and 3.4 (`lem:kernelHtrivial`) -/

private theorem prefix_disjoint_of_ne {α : Type} {ℓ : ℕ} {u₁ u₂ : Fin ℓ → α} (hne : u₁ ≠ u₂) :
    Disjoint (({List.ofFn u₁} : Language α) * ⊤) (({List.ofFn u₂} : Language α) * ⊤) := by
  rw [disjoint_lang_iff]
  intro w hw1 hw2
  rw [mem_prefixLang] at hw1 hw2
  obtain ⟨r₁, hr₁⟩ := hw1
  obtain ⟨r₂, hr₂⟩ := hw2
  have htake : List.ofFn u₁ = List.ofFn u₂ := by
    have h1 : w.take ℓ = List.ofFn u₁ := by
      rw [← hr₁]
      simp
    have h2 : w.take ℓ = List.ofFn u₂ := by
      rw [← hr₂]
      simp
    exact h1.symm.trans h2
  apply hne
  funext i
  have hget := congrArg (fun l : List α ↦ l[i.1]?) htake
  simpa using hget

private theorem suffix_disjoint_of_ne {α : Type} {ℓ : ℕ} {v₁ v₂ : Fin ℓ → α} (hne : v₁ ≠ v₂) :
    Disjoint ((⊤ : Language α) * {List.ofFn v₁}) ((⊤ : Language α) * {List.ofFn v₂}) := by
  rw [disjoint_lang_iff]
  intro w hw1 hw2
  rw [mem_suffixLang] at hw1 hw2
  obtain ⟨r₁, hr₁⟩ := hw1
  obtain ⟨r₂, hr₂⟩ := hw2
  have hdrop : List.ofFn v₁ = List.ofFn v₂ := by
    have h1 : w.drop (w.length - ℓ) = List.ofFn v₁ := by
      rw [← hr₁]
      have hlen : (r₁ ++ List.ofFn v₁).length - ℓ = r₁.length := by simp
      rw [hlen, List.drop_left]
    have h2 : w.drop (w.length - ℓ) = List.ofFn v₂ := by
      rw [← hr₂]
      have hlen : (r₂ ++ List.ofFn v₂).length - ℓ = r₂.length := by simp
      rw [hlen, List.drop_left]
    exact h1.symm.trans h2
  apply hne
  funext i
  have hget := congrArg (fun l : List α ↦ l[i.1]?) hdrop
  simpa using hget

private theorem hasDensity_prefixLang {α : Type} [Fintype α] [Nonempty α] (u : List α) :
    HasDensity (({u} : Language α) * ⊤) (((Fintype.card α : ℝ) ^ u.length)⁻¹) := by
  have heq : ({u} : Language α) * ⊤ = ({u} : Language α) * ⊤ * {[]} := by
    apply Language.ext
    intro w
    rw [mem_prefixLang, mem_prefixSuffixLang]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r, by simp⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, by simpa using hr⟩
  rw [heq]
  simpa using hasDensity_prefixSuffix u []

private theorem hasDensity_suffixLang {α : Type} [Fintype α] [Nonempty α] (v : List α) :
    HasDensity ((⊤ : Language α) * {v}) (((Fintype.card α : ℝ) ^ v.length)⁻¹) := by
  have heq : (⊤ : Language α) * {v} = ({[]} : Language α) * ⊤ * {v} := by
    apply Language.ext
    intro w
    rw [mem_suffixLang, mem_prefixSuffixLang]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r, by simp⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, by simpa using hr⟩
  rw [heq]
  simpa using hasDensity_prefixSuffix [] v

private theorem finite_short_words {α : Type} [Finite α] (N : ℕ) :
    ({w : List α | w.length < N} : Set (List α)).Finite := by
  let f : {w : List α // w.length < N} → (Fin N → Option α) := fun w i ↦ w.1[i.1]?
  have hinj : Function.Injective f := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    apply Subtype.ext
    apply List.ext_getElem?
    intro n
    by_cases hn : n < N
    · exact congrFun h ⟨n, hn⟩
    · push Not at hn
      change w₁[n]? = w₂[n]?
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have _ : Finite {w : List α // w.length < N} := Finite.of_injective f hinj
  exact Set.toFinite _

/-- **Lemma 3.2 (`lem:zeroone`, part 1)**: every null regular language is `GD`-measurable. -/
theorem mem_ext_generalisedDefinite_of_isNull {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hreg : L.IsRegular) (hnull : IsNull L) :
    L ∈ ext (generalisedDefinite α) := by
  classical
  obtain ⟨w, hw⟩ := (isNull_iff_exists_forbiddenWord hreg).mp hnull
  have htend_compl : Tendsto (lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ)) atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_lengthFreq_factor_one w)
    rw [sub_self] at h1
    refine h1.congr fun k ↦ ?_
    rw [lengthFreq_compl]
  rw [mem_ext_iff, isCMeasurable_iff_forall_eps]
  intro ε hε
  obtain ⟨ℓ, hℓ⟩ := (Metric.tendsto_atTop.mp htend_compl) ε hε
  have hℓ_lt : lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ) ℓ < ε := by
    have hd := hℓ ℓ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lengthFreq_nonneg _ ℓ)] at hd
    exact hd
  let E : Language α := {x : List α | x.length < ℓ}
  let S : Finset (Fin ℓ → α) :=
    Finset.univ.filter fun u : Fin ℓ → α ↦ List.ofFn u ∈ ((⊤ : Language α) * {w} * ⊤)ᶜ
  let P : (Fin ℓ → α) → Language α := fun u ↦ ({List.ofFn u} : Language α) * ⊤
  let M : Language α := E + ⨆ u ∈ S, P u
  have hE_gd : E ∈ generalisedDefinite α := by
    rw [mem_generalisedDefinite_iff_normalForm]
    refine ⟨ℓ, ?_⟩
    rw [hasGDNormalForm_iff]
    refine ⟨E, ∅, fun x hx ↦ by change x.length < ℓ at hx; omega, by simp, ?_⟩
    apply Language.ext
    intro x
    simp only [Language.mem_add, Language.mem_iSup, Set.mem_empty_iff_false, IsEmpty.exists_iff,
      exists_false, or_false]
  have hP_gd : ∀ u : Fin ℓ → α, P u ∈ generalisedDefinite α := fun u ↦
    mem_generalisedDefinite_iff_boolClosure.mpr (subset_boolClosure _ ⟨List.ofFn u, Or.inl rfl⟩)
  have hM_gd : M ∈ generalisedDefinite α :=
    (isBoolClosed_iff.mp (generalisedDefinite_isBoolClosed α)).2.2 E hE_gd _
      ((generalisedDefinite_isBoolClosed α).biSup_mem S fun u _ ↦ hP_gd u)
  have hLM : L ≤ M := by
    intro x hxL
    change x ∈ E + ⨆ u ∈ S, P u
    rw [Language.mem_add]
    by_cases hlen : x.length < ℓ
    · exact Or.inl hlen
    · push Not at hlen
      right
      simp only [Language.mem_iSup]
      let u : Fin ℓ → α := fun i ↦ x[i.1]'(by omega)
      have hofFn : List.ofFn u = x.take ℓ := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          simp [u]
      have hu_mem : u ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_compl_lang]
        intro hfac
        rw [mem_factorLang] at hfac
        obtain ⟨p, s, hps⟩ := hfac
        have hx_fac : x ∈ (⊤ : Language α) * {w} * ⊤ := by
          rw [mem_factorLang]
          refine ⟨p, s ++ x.drop ℓ, ?_⟩
          rw [← List.append_assoc, hps, hofFn, List.take_append_drop]
        have hmem : x ∈ L ⊓ ((⊤ : Language α) * {w} * ⊤) := ⟨hxL, hx_fac⟩
        rw [isForbiddenWord_iff.mp hw] at hmem
        exact Language.notMem_zero x hmem
      refine ⟨u, hu_mem, ?_⟩
      change x ∈ ({List.ofFn u} : Language α) * ⊤
      rw [mem_prefixLang, hofFn]
      exact ⟨x.drop ℓ, List.take_append_drop ℓ x⟩
  have hdisj_S : (S : Set (Fin ℓ → α)).PairwiseDisjoint P := by
    intro u₁ _ u₂ _ hne
    exact prefix_disjoint_of_ne hne
  have hsup_dens : HasDensity (⨆ u ∈ S, P u)
      (lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ) ℓ) := by
    have hsum := HasDensity.biSup_disjoint S hdisj_S (fun u _ ↦ by
      simpa only [List.length_ofFn] using hasDensity_prefixLang (List.ofFn u))
    have hval : (∑ _u ∈ S, ((Fintype.card α : ℝ) ^ ℓ)⁻¹) =
        lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ) ℓ := by
      rw [lengthFreq_eq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rwa [hval] at hsum
  have hdisj_EM : Disjoint E (⨆ u ∈ S, P u) := by
    rw [disjoint_lang_iff]
    intro x hxE hxP
    have hlt : x.length < ℓ := hxE
    simp only [Language.mem_iSup] at hxP
    obtain ⟨u, _, hxu⟩ := hxP
    rw [mem_prefixLang] at hxu
    obtain ⟨r, rfl⟩ := hxu
    simp only [List.length_append, List.length_ofFn] at hlt
    omega
  have hE_dens : HasDensity E 0 := hasDensity_finite (finite_short_words ℓ)
  have hM_dens : HasDensity M (lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ) ℓ) := by
    simpa only [zero_add] using hE_dens.add_disjoint hdisj_EM hsup_dens
  exact ⟨0, (isBoolClosed_iff.mp (generalisedDefinite_isBoolClosed α)).1, M, hM_gd,
    bot_le, hLM, 0, lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ) ℓ, hasDensity_zero, hM_dens,
    by linarith⟩

/-- **Lemma 3.2 (`lem:zeroone`, part 2)**: every co-null regular language is `GD`-measurable. -/
theorem mem_ext_generalisedDefinite_of_isCoNull {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hreg : L.IsRegular) (hconull : IsCoNull L) :
    L ∈ ext (generalisedDefinite α) := by
  have hreg_c : Lᶜ.IsRegular := by
    have _ : Finite L.SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
    have hrec : Recognizes L.SyntacticMonoid L :=
      recognizes_iff.mpr ⟨L.homSyntacticMonoid,
        (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L, syntacticMonoid_recognizes L⟩
    exact isRegular_of_recognizes (recognizes_compl hrec)
  have hnull_c : IsNull Lᶜ := by
    rw [isNull_iff]
    simpa only [sub_self] using (isCoNull_iff.mp hconull).compl
  have hc_mem : Lᶜ ∈ ext (generalisedDefinite α) :=
    mem_ext_generalisedDefinite_of_isNull hreg_c hnull_c
  have hbool : IsBoolClosed (ext (generalisedDefinite α)) :=
    ext_isBoolClosed_of_isBoolClosed (generalisedDefinite_isBoolClosed α)
      fun K hK ↦ exists_density_of_isRegular (isRegular_of_mem_generalisedDefinite hK)
  have hcc : (Lᶜ)ᶜ = L := compl_compl L
  rw [← hcc]
  exact (isBoolClosed_iff.mp hbool).2.1 Lᶜ hc_mem

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (r : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (r i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Lemma 3.3 (`lem:fiberinner`)**: if `C ⊆ REG_A` is Boolean-closed, `η : A* →* M` maps into a
finite monoid `M`, `L = η⁻¹(η(L))`, and every fiber `η⁻¹(m)` has an inner convergent sequence in
`C`, then `L` is `C`-measurable. -/
theorem isCMeasurable_of_fiber_inner {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} (hC_reg : ∀ K ∈ C, K.IsRegular) (hC_bool : IsBoolClosed C)
    {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) {L : Language α}
    (hL_rec : (η ∘ FreeMonoid.ofList) ⁻¹' ((η ∘ FreeMonoid.ofList) '' L) = L)
    (hfib : ∀ m : M, ∃ seq, ConvergesFromInner C ((η ∘ FreeMonoid.ofList) ⁻¹' {m}) seq) :
    IsCMeasurable C L := by
  classical
  let _ := hC_reg
  let _ : Fintype M := Fintype.ofFinite M
  let fib : M → Language α := fun m ↦ (η ∘ FreeMonoid.ofList) ⁻¹' {m}
  let seq : M → ℕ → Language α := fun m ↦ Classical.choose (hfib m)
  have hseq_spec : ∀ m : M, ConvergesFromInner C (fib m) (seq m) :=
    fun m ↦ Classical.choose_spec (hfib m)
  let r : M → ℝ := fun m ↦ Classical.choose (convergesFromInner_iff.mp (hseq_spec m))
  have hr_spec : ∀ m : M, HasDensity (fib m) (r m) ∧
      ∃ f : ℕ → ℝ, (∀ n, seq m n ∈ C ∧ seq m n ≤ fib m ∧ HasDensity (seq m n) (f n)) ∧
        Tendsto f atTop (𝓝 (r m)) :=
    fun m ↦ Classical.choose_spec (convergesFromInner_iff.mp (hseq_spec m))
  let f : M → ℕ → ℝ := fun m ↦ Classical.choose (hr_spec m).2
  have hf_spec : ∀ m : M,
      (∀ n, seq m n ∈ C ∧ seq m n ≤ fib m ∧ HasDensity (seq m n) (f m n)) ∧
        Tendsto (f m) atTop (𝓝 (r m)) :=
    fun m ↦ Classical.choose_spec (hr_spec m).2
  let P : Set M := (η ∘ FreeMonoid.ofList) '' L
  let Pf : Finset M := Finset.univ.filter (· ∈ P)
  let Qf : Finset M := Finset.univ.filter (· ∉ P)
  have hfib_disj : ∀ S : Finset M, (S : Set M).PairwiseDisjoint fib := by
    intro S m₁ _ m₂ _ hne
    change Disjoint (fib m₁) (fib m₂)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact hne (Eq.trans hw1.symm hw2)
  have hseq_disj : ∀ (S : Finset M) (n : ℕ), (S : Set M).PairwiseDisjoint (fun m ↦ seq m n) := by
    intro S n m₁ _ m₂ _ hne
    change Disjoint (seq m₁ n) (seq m₂ n)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact disjoint_lang_iff.mp
      (hfib_disj Finset.univ (Finset.mem_univ m₁) (Finset.mem_univ m₂) hne)
      w (((hf_spec m₁).1 n).2.1 hw1) (((hf_spec m₂).1 n).2.1 hw2)
  have hL_eq : L = ⨆ m ∈ Pf, fib m := by
    apply Language.ext
    intro w
    simp only [Language.mem_iSup]
    constructor
    · intro hw
      exact ⟨η (FreeMonoid.ofList w),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw, rfl⟩⟩, rfl⟩
    · rintro ⟨m, hm, hwm⟩
      have hwm' : η (FreeMonoid.ofList w) = m := hwm
      have hmemP : η (FreeMonoid.ofList w) ∈ P := hwm' ▸ (Finset.mem_filter.mp hm).2
      rw [← hL_rec]
      exact hmemP
  have hLc_eq : Lᶜ = ⨆ m ∈ Qf, fib m := by
    apply Language.ext
    intro w
    rw [mem_compl_lang]
    simp only [Language.mem_iSup]
    constructor
    · intro hw
      refine ⟨η (FreeMonoid.ofList w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro hmemP
      apply hw
      rw [← hL_rec]
      exact hmemP
    · rintro ⟨m, hm, hwm⟩ hwL
      have hwm' : η (FreeMonoid.ofList w) = m := hwm
      exact (Finset.mem_filter.mp hm).2 (hwm' ▸ ⟨w, hwL, rfl⟩)
  have hL_dens : HasDensity L (∑ m ∈ Pf, r m) := by
    rw [hL_eq]
    exact HasDensity.biSup_disjoint Pf (hfib_disj Pf) (fun m _ ↦ (hr_spec m).1)
  have hLc_dens : HasDensity Lᶜ (∑ m ∈ Qf, r m) := by
    rw [hLc_eq]
    exact HasDensity.biSup_disjoint Qf (hfib_disj Qf) (fun m _ ↦ (hr_spec m).1)
  have hsum_compl : 1 - ∑ m ∈ Qf, r m = ∑ m ∈ Pf, r m := by
    have h1 : 1 - ∑ m ∈ Pf, r m = ∑ m ∈ Qf, r m := hL_dens.compl.unique hLc_dens
    linarith
  rw [isCMeasurable_iff_exists_inner_outer]
  constructor
  · refine ⟨fun n ↦ ⨆ m ∈ Pf, seq m n, ?_⟩
    rw [convergesFromInner_iff]
    refine ⟨∑ m ∈ Pf, r m, hL_dens, fun n ↦ ∑ m ∈ Pf, f m n, fun n ↦ ⟨?_, ?_, ?_⟩, ?_⟩
    · exact hC_bool.biSup_mem Pf fun m _ ↦ ((hf_spec m).1 n).1
    · rw [hL_eq]
      intro w hw
      change w ∈ ⨆ m ∈ Pf, seq m n at hw
      change w ∈ ⨆ m ∈ Pf, fib m
      simp only [Language.mem_iSup] at hw ⊢
      obtain ⟨m, hm, hwm⟩ := hw
      exact ⟨m, hm, ((hf_spec m).1 n).2.1 hwm⟩
    · exact HasDensity.biSup_disjoint Pf (hseq_disj Pf n) fun m _ ↦ ((hf_spec m).1 n).2.2
    · exact tendsto_finset_sum_real Pf f r fun m _ ↦ (hf_spec m).2
  · refine ⟨fun n ↦ (⨆ m ∈ Qf, seq m n)ᶜ, ?_⟩
    rw [convergesFromOuter_iff]
    refine ⟨∑ m ∈ Pf, r m, hL_dens, fun n ↦ 1 - ∑ m ∈ Qf, f m n, fun n ↦ ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (isBoolClosed_iff.mp hC_bool).2.1 _
        (hC_bool.biSup_mem Qf fun m _ ↦ ((hf_spec m).1 n).1)
    · have hsub : (⨆ m ∈ Qf, seq m n) ≤ Lᶜ := by
        rw [hLc_eq]
        intro w hw
        change w ∈ ⨆ m ∈ Qf, seq m n at hw
        change w ∈ ⨆ m ∈ Qf, fib m
        simp only [Language.mem_iSup] at hw ⊢
        obtain ⟨m, hm, hwm⟩ := hw
        exact ⟨m, hm, ((hf_spec m).1 n).2.1 hwm⟩
      simpa only [compl_compl] using compl_le_compl hsub
    · exact (HasDensity.biSup_disjoint Qf (hseq_disj Qf n) fun m _ ↦ ((hf_spec m).1 n).2.2).compl
    · rw [← hsum_compl]
      exact tendsto_const_nhds.sub (tendsto_finset_sum_real Qf f r fun m _ ↦ (hf_spec m).2)

private theorem convergesFromInner_gd_rightPrincipal {α : Type} [Fintype α] [Nonempty α]
    {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) (hsurj : Function.Surjective η) {m : M} (hm : m ∈ kernel M) :
    ∃ seq, ConvergesFromInner (generalisedDefinite α)
      ((η ∘ FreeMonoid.ofList) ⁻¹' rightPrincipal m) seq := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  have hK := isTwoSidedIdeal_iff.mp (kernel_isTwoSidedIdeal M)
  obtain ⟨k₀, hk₀⟩ := hK.1
  obtain ⟨wk, hwk⟩ := hsurj k₀
  let Kfin : Finset M := Finset.univ.filter (· ∈ kernel M)
  let SR : Finset (Set M) := Kfin.image rightPrincipal
  have hSR_min : ∀ I ∈ SR, IsMinimalRightIdeal I := by
    intro I hI
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hI
    exact rightPrincipal_isMinimal_of_mem_kernel (Finset.mem_filter.mp hn).2
  have hSR_sub : ∀ I ∈ SR, I ⊆ kernel M := by
    intro I hI
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hI
    intro z hz
    obtain ⟨t, rfl⟩ := mem_rightPrincipal.mp hz
    exact (hK.2 n (Finset.mem_filter.mp hn).2 t).2
  have hRm_mem : rightPrincipal m ∈ SR :=
    Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩, rfl⟩
  let pre : Set M → Language α := fun I ↦ (η ∘ FreeMonoid.ofList) ⁻¹' I
  have hpre_reg : ∀ I : Set M, (pre I).IsRegular :=
    fun I ↦ Language.IsRegular.of_finite_monoid η I
  let dI : Set M → ℝ := fun I ↦ Classical.choose (exists_density_of_isRegular (hpre_reg I))
  have hdI : ∀ I : Set M, HasDensity (pre I) (dI I) :=
    fun I ↦ Classical.choose_spec (exists_density_of_isRegular (hpre_reg I))
  have hSR_disj : (SR : Set (Set M)).PairwiseDisjoint pre := by
    intro I₁ hI₁ I₂ hI₂ hne
    change Disjoint (pre I₁) (pre I₂)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    have hdisj := minimalRightIdeal_disjoint_of_ne (hSR_min I₁ hI₁) (hSR_min I₂ hI₂) hne
    exact Set.disjoint_left.mp hdisj hw1 hw2
  have hK_eq : ((η ∘ FreeMonoid.ofList) ⁻¹' kernel M : Language α) = ⨆ I ∈ SR, pre I := by
    apply Language.ext
    intro w
    simp only [Language.mem_iSup]
    constructor
    · intro hw
      have hw' : η (FreeMonoid.ofList w) ∈ kernel M := hw
      refine ⟨rightPrincipal (η (FreeMonoid.ofList w)),
        Finset.mem_image.mpr ⟨η (FreeMonoid.ofList w),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩, ?_⟩
      change η (FreeMonoid.ofList w) ∈ rightPrincipal (η (FreeMonoid.ofList w))
      exact mem_rightPrincipal.mpr ⟨1, mul_one _⟩
    · rintro ⟨I, hI, hwI⟩
      exact hSR_sub I hI hwI
  have hsum_dI : ∑ I ∈ SR, dI I = 1 := by
    have h1 : HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' kernel M) (∑ I ∈ SR, dI I) := by
      rw [hK_eq]
      exact HasDensity.biSup_disjoint SR hSR_disj (fun I _ ↦ hdI I)
    exact h1.unique (hasDensity_kernel_preimage_one η hsurj)
  let U (I : Set M) (ℓ : ℕ) : Finset (Fin ℓ → α) :=
    Finset.univ.filter fun u : Fin ℓ → α ↦ rightPrincipal (η (FreeMonoid.ofList (List.ofFn u))) ⊆ I
  let A : Set M → ℕ → Language α := fun I ℓ ↦
    ⨆ u ∈ U I ℓ, ({List.ofFn u} : Language α) * ⊤
  have hA_gd : ∀ I ℓ, A I ℓ ∈ generalisedDefinite α := fun I ℓ ↦
    (generalisedDefinite_isBoolClosed α).biSup_mem (U I ℓ) fun u _ ↦
      mem_generalisedDefinite_iff_boolClosure.mpr (subset_boolClosure _ ⟨List.ofFn u, Or.inl rfl⟩)
  have hA_sub : ∀ I ℓ, A I ℓ ≤ pre I := by
    intro I ℓ w hw
    change w ∈ ⨆ u ∈ U I ℓ, ({List.ofFn u} : Language α) * ⊤ at hw
    simp only [Language.mem_iSup] at hw
    obtain ⟨u, hu, hwu⟩ := hw
    rw [mem_prefixLang] at hwu
    obtain ⟨r, rfl⟩ := hwu
    have hsub := (Finset.mem_filter.mp hu).2
    change η (FreeMonoid.ofList (List.ofFn u ++ r)) ∈ I
    rw [FreeMonoid.ofList_append, map_mul]
    exact hsub (mem_rightPrincipal.mpr ⟨η (FreeMonoid.ofList r), rfl⟩)
  have hA_dens : ∀ I ℓ,
      HasDensity (A I ℓ) (((U I ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ)) := by
    intro I ℓ
    have hdisj : (U I ℓ : Set (Fin ℓ → α)).PairwiseDisjoint
        (fun u ↦ ({List.ofFn u} : Language α) * ⊤) :=
      fun u₁ _ u₂ _ hne ↦ prefix_disjoint_of_ne hne
    have hsum := HasDensity.biSup_disjoint (U I ℓ) hdisj (fun u _ ↦ by
      simpa only [List.length_ofFn] using hasDensity_prefixLang (List.ofFn u))
    simpa only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hsum
  have hU_disj : ∀ ℓ, (SR : Set (Set M)).PairwiseDisjoint (fun I ↦ U I ℓ) := by
    intro ℓ I₁ hI₁ I₂ hI₂ hne
    change Disjoint (U I₁ ℓ) (U I₂ ℓ)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2 (mem_rightPrincipal.mpr ⟨1, mul_one _⟩)
    have h2 := (Finset.mem_filter.mp hu2).2 (mem_rightPrincipal.mpr ⟨1, mul_one _⟩)
    exact Set.disjoint_left.mp
      (minimalRightIdeal_disjoint_of_ne (hSR_min I₁ hI₁) (hSR_min I₂ hI₂) hne) h1 h2
  have hsum_card_ge : ∀ ℓ : ℕ,
      (Finset.univ.filter fun u : Fin ℓ → α ↦
        List.ofFn u ∈ (⊤ : Language α) * {wk.toList} * ⊤).card ≤
      ∑ I ∈ SR, (U I ℓ).card := by
    intro ℓ
    rw [← Finset.card_biUnion (hU_disj ℓ)]
    refine Finset.card_le_card fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [mem_factorLang] at hu
    obtain ⟨p, s, hps⟩ := hu
    have huK : η (FreeMonoid.ofList (List.ofFn u)) ∈ kernel M := by
      rw [← hps, FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul]
      change η (FreeMonoid.ofList p) * η wk * η (FreeMonoid.ofList s) ∈ kernel M
      rw [hwk]
      exact (hK.2 _ (hK.2 k₀ hk₀ _).1 _).2
    refine Finset.mem_biUnion.mpr ⟨rightPrincipal (η (FreeMonoid.ofList (List.ofFn u))), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨η (FreeMonoid.ofList (List.ofFn u)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl⟩
  have hgap_le : ∀ ℓ : ℕ,
      dI (rightPrincipal m) - ((U (rightPrincipal m) ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ) ≤
        1 - lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ := by
    intro ℓ
    have hterm_nonneg : ∀ I ∈ SR,
        0 ≤ dI I - ((U I ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ) := by
      intro I _
      have hle := (hA_dens I ℓ).mono (hA_sub I ℓ) (hdI I)
      linarith
    have hsingle := Finset.single_le_sum hterm_nonneg hRm_mem
    have hsum_sub : ∑ I ∈ SR, (dI I - ((U I ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ)) =
        1 - (∑ I ∈ SR, ((U I ℓ).card : ℝ)) / ((Fintype.card α : ℝ) ^ ℓ) := by
      rw [Finset.sum_sub_distrib, hsum_dI]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hfreq_le : lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ ≤
        (∑ I ∈ SR, ((U I ℓ).card : ℝ)) / ((Fintype.card α : ℝ) ^ ℓ) := by
      rw [lengthFreq_eq, ← Nat.cast_sum]
      gcongr
      exact hsum_card_ge ℓ
    linarith
  refine ⟨fun ℓ ↦ A (rightPrincipal m) ℓ, ?_⟩
  change ConvergesFromInner (generalisedDefinite α) (pre (rightPrincipal m)) _
  rw [convergesFromInner_iff]
  refine ⟨dI (rightPrincipal m), hdI (rightPrincipal m),
    fun ℓ ↦ ((U (rightPrincipal m) ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ),
    fun ℓ ↦ ⟨hA_gd _ ℓ, hA_sub _ ℓ, hA_dens _ ℓ⟩, ?_⟩
  have hsub0 : Tendsto (fun ℓ ↦ 1 - lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_lengthFreq_factor_one wk.toList)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun ℓ ↦ dI (rightPrincipal m) - (1 - lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ))
    (h := fun _ ↦ dI (rightPrincipal m)) ?_ tendsto_const_nhds
    (fun ℓ ↦ by linarith [hgap_le ℓ])
    (fun ℓ ↦ (hA_dens _ ℓ).mono (hA_sub _ ℓ) (hdI _))
  simpa only [sub_zero] using tendsto_const_nhds.sub hsub0

private theorem convergesFromInner_gd_leftPrincipal {α : Type} [Fintype α] [Nonempty α]
    {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) (hsurj : Function.Surjective η) {m : M} (hm : m ∈ kernel M) :
    ∃ seq, ConvergesFromInner (generalisedDefinite α)
      ((η ∘ FreeMonoid.ofList) ⁻¹' leftPrincipal m) seq := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  have hK := isTwoSidedIdeal_iff.mp (kernel_isTwoSidedIdeal M)
  obtain ⟨k₀, hk₀⟩ := hK.1
  obtain ⟨wk, hwk⟩ := hsurj k₀
  let Kfin : Finset M := Finset.univ.filter (· ∈ kernel M)
  let SL : Finset (Set M) := Kfin.image leftPrincipal
  have hSL_min : ∀ I ∈ SL, IsMinimalLeftIdeal I := by
    intro I hI
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hI
    exact leftPrincipal_isMinimal_of_mem_kernel (Finset.mem_filter.mp hn).2
  have hSL_sub : ∀ I ∈ SL, I ⊆ kernel M := by
    intro I hI
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hI
    intro z hz
    obtain ⟨t, rfl⟩ := mem_leftPrincipal.mp hz
    exact (hK.2 n (Finset.mem_filter.mp hn).2 t).1
  have hLm_mem : leftPrincipal m ∈ SL :=
    Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩, rfl⟩
  let pre : Set M → Language α := fun I ↦ (η ∘ FreeMonoid.ofList) ⁻¹' I
  have hpre_reg : ∀ I : Set M, (pre I).IsRegular :=
    fun I ↦ Language.IsRegular.of_finite_monoid η I
  let dI : Set M → ℝ := fun I ↦ Classical.choose (exists_density_of_isRegular (hpre_reg I))
  have hdI : ∀ I : Set M, HasDensity (pre I) (dI I) :=
    fun I ↦ Classical.choose_spec (exists_density_of_isRegular (hpre_reg I))
  have hSL_disj : (SL : Set (Set M)).PairwiseDisjoint pre := by
    intro I₁ hI₁ I₂ hI₂ hne
    change Disjoint (pre I₁) (pre I₂)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    have hdisj := minimalLeftIdeal_disjoint_of_ne (hSL_min I₁ hI₁) (hSL_min I₂ hI₂) hne
    exact Set.disjoint_left.mp hdisj hw1 hw2
  have hK_eq : ((η ∘ FreeMonoid.ofList) ⁻¹' kernel M : Language α) = ⨆ I ∈ SL, pre I := by
    apply Language.ext
    intro w
    simp only [Language.mem_iSup]
    constructor
    · intro hw
      have hw' : η (FreeMonoid.ofList w) ∈ kernel M := hw
      refine ⟨leftPrincipal (η (FreeMonoid.ofList w)),
        Finset.mem_image.mpr ⟨η (FreeMonoid.ofList w),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩, ?_⟩
      change η (FreeMonoid.ofList w) ∈ leftPrincipal (η (FreeMonoid.ofList w))
      exact mem_leftPrincipal.mpr ⟨1, one_mul _⟩
    · rintro ⟨I, hI, hwI⟩
      exact hSL_sub I hI hwI
  have hsum_dI : ∑ I ∈ SL, dI I = 1 := by
    have h1 : HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' kernel M) (∑ I ∈ SL, dI I) := by
      rw [hK_eq]
      exact HasDensity.biSup_disjoint SL hSL_disj (fun I _ ↦ hdI I)
    exact h1.unique (hasDensity_kernel_preimage_one η hsurj)
  let V (I : Set M) (ℓ : ℕ) : Finset (Fin ℓ → α) :=
    Finset.univ.filter fun v : Fin ℓ → α ↦ leftPrincipal (η (FreeMonoid.ofList (List.ofFn v))) ⊆ I
  let B : Set M → ℕ → Language α := fun I ℓ ↦
    ⨆ v ∈ V I ℓ, (⊤ : Language α) * {List.ofFn v}
  have hB_gd : ∀ I ℓ, B I ℓ ∈ generalisedDefinite α := fun I ℓ ↦
    (generalisedDefinite_isBoolClosed α).biSup_mem (V I ℓ) fun v _ ↦
      mem_generalisedDefinite_iff_boolClosure.mpr (subset_boolClosure _ ⟨List.ofFn v, Or.inr rfl⟩)
  have hB_sub : ∀ I ℓ, B I ℓ ≤ pre I := by
    intro I ℓ w hw
    change w ∈ ⨆ v ∈ V I ℓ, (⊤ : Language α) * {List.ofFn v} at hw
    simp only [Language.mem_iSup] at hw
    obtain ⟨v, hv, hwv⟩ := hw
    rw [mem_suffixLang] at hwv
    obtain ⟨r, rfl⟩ := hwv
    have hsub := (Finset.mem_filter.mp hv).2
    change η (FreeMonoid.ofList (r ++ List.ofFn v)) ∈ I
    rw [FreeMonoid.ofList_append, map_mul]
    exact hsub (mem_leftPrincipal.mpr ⟨η (FreeMonoid.ofList r), rfl⟩)
  have hB_dens : ∀ I ℓ,
      HasDensity (B I ℓ) (((V I ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ)) := by
    intro I ℓ
    have hdisj : (V I ℓ : Set (Fin ℓ → α)).PairwiseDisjoint
        (fun v ↦ (⊤ : Language α) * {List.ofFn v}) :=
      fun v₁ _ v₂ _ hne ↦ suffix_disjoint_of_ne hne
    have hsum := HasDensity.biSup_disjoint (V I ℓ) hdisj (fun v _ ↦ by
      simpa only [List.length_ofFn] using hasDensity_suffixLang (List.ofFn v))
    simpa only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hsum
  have hV_disj : ∀ ℓ, (SL : Set (Set M)).PairwiseDisjoint (fun I ↦ V I ℓ) := by
    intro ℓ I₁ hI₁ I₂ hI₂ hne
    change Disjoint (V I₁ ℓ) (V I₂ ℓ)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2 (mem_leftPrincipal.mpr ⟨1, one_mul _⟩)
    have h2 := (Finset.mem_filter.mp hv2).2 (mem_leftPrincipal.mpr ⟨1, one_mul _⟩)
    exact Set.disjoint_left.mp
      (minimalLeftIdeal_disjoint_of_ne (hSL_min I₁ hI₁) (hSL_min I₂ hI₂) hne) h1 h2
  have hsum_card_ge : ∀ ℓ : ℕ,
      (Finset.univ.filter fun v : Fin ℓ → α ↦
        List.ofFn v ∈ (⊤ : Language α) * {wk.toList} * ⊤).card ≤
      ∑ I ∈ SL, (V I ℓ).card := by
    intro ℓ
    rw [← Finset.card_biUnion (hV_disj ℓ)]
    refine Finset.card_le_card fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [mem_factorLang] at hv
    obtain ⟨p, s, hps⟩ := hv
    have hvK : η (FreeMonoid.ofList (List.ofFn v)) ∈ kernel M := by
      rw [← hps, FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul]
      change η (FreeMonoid.ofList p) * η wk * η (FreeMonoid.ofList s) ∈ kernel M
      rw [hwk]
      exact (hK.2 _ (hK.2 k₀ hk₀ _).1 _).2
    refine Finset.mem_biUnion.mpr ⟨leftPrincipal (η (FreeMonoid.ofList (List.ofFn v))), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨η (FreeMonoid.ofList (List.ofFn v)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl⟩
  have hgap_le : ∀ ℓ : ℕ,
      dI (leftPrincipal m) - ((V (leftPrincipal m) ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ) ≤
        1 - lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ := by
    intro ℓ
    have hterm_nonneg : ∀ I ∈ SL,
        0 ≤ dI I - ((V I ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ) := by
      intro I _
      have hle := (hB_dens I ℓ).mono (hB_sub I ℓ) (hdI I)
      linarith
    have hsingle := Finset.single_le_sum hterm_nonneg hLm_mem
    have hsum_sub : ∑ I ∈ SL, (dI I - ((V I ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ)) =
        1 - (∑ I ∈ SL, ((V I ℓ).card : ℝ)) / ((Fintype.card α : ℝ) ^ ℓ) := by
      rw [Finset.sum_sub_distrib, hsum_dI]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hfreq_le : lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ ≤
        (∑ I ∈ SL, ((V I ℓ).card : ℝ)) / ((Fintype.card α : ℝ) ^ ℓ) := by
      rw [lengthFreq_eq, ← Nat.cast_sum]
      gcongr
      exact hsum_card_ge ℓ
    linarith
  refine ⟨fun ℓ ↦ B (leftPrincipal m) ℓ, ?_⟩
  change ConvergesFromInner (generalisedDefinite α) (pre (leftPrincipal m)) _
  rw [convergesFromInner_iff]
  refine ⟨dI (leftPrincipal m), hdI (leftPrincipal m),
    fun ℓ ↦ ((V (leftPrincipal m) ℓ).card : ℝ) / ((Fintype.card α : ℝ) ^ ℓ),
    fun ℓ ↦ ⟨hB_gd _ ℓ, hB_sub _ ℓ, hB_dens _ ℓ⟩, ?_⟩
  have hsub0 : Tendsto (fun ℓ ↦ 1 - lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_lengthFreq_factor_one wk.toList)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun ℓ ↦ dI (leftPrincipal m) - (1 - lengthFreq ((⊤ : Language α) * {wk.toList} * ⊤) ℓ))
    (h := fun _ ↦ dI (leftPrincipal m)) ?_ tendsto_const_nhds
    (fun ℓ ↦ by linarith [hgap_le ℓ])
    (fun ℓ ↦ (hB_dens _ ℓ).mono (hB_sub _ ℓ) (hdI _))
  simpa only [sub_zero] using tendsto_const_nhds.sub hsub0

/-- **Lemma 3.4 (`lem:kernelHtrivial`)**: if `L` is regular and every `H`-class in the kernel of
`L.SyntacticMonoid` is trivial, then `L` is `GD`-measurable. -/
theorem mem_ext_gd_of_kernel_isHTrivial {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hreg : L.IsRegular)
    (hK_triv : ∀ m ∈ kernel L.SyntacticMonoid, ∀ n, GreenH m n → m = n) :
    L ∈ ext (generalisedDefinite α) := by
  classical
  have _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  let η := L.homSyntacticMonoid
  have hsurj : Function.Surjective η := homSyntacticMonoid_surjective L
  rw [mem_ext_iff]
  refine isCMeasurable_of_fiber_inner
    (fun _ h ↦ isRegular_of_mem_generalisedDefinite h)
    (generalisedDefinite_isBoolClosed α) η (syntacticMonoid_recognizes L) ?_
  intro m
  let fibM : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' {m}
  change ∃ seq, ConvergesFromInner (generalisedDefinite α) fibM seq
  by_cases hm : m ∈ kernel L.SyntacticMonoid
  · let preR : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' rightPrincipal m
    let preL : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' leftPrincipal m
    obtain ⟨seqR, hseqR⟩ := convergesFromInner_gd_rightPrincipal η hsurj hm
    obtain ⟨seqL, hseqL⟩ := convergesFromInner_gd_leftPrincipal η hsurj hm
    have hseqR' : ConvergesFromInner (generalisedDefinite α) preR seqR := hseqR
    have hseqL' : ConvergesFromInner (generalisedDefinite α) preL seqL := hseqL
    rw [convergesFromInner_iff] at hseqR' hseqL'
    obtain ⟨rR, hrR, fR, hfR, htendR⟩ := hseqR'
    obtain ⟨rL, hrL, fL, hfL, htendL⟩ := hseqL'
    have hfib_eq : fibM = preR ⊓ preL := by
      have hH := greenHClass_eq_inter_of_mem_kernel hm
      apply Language.ext
      intro w
      rw [mem_inf_lang]
      change η (FreeMonoid.ofList w) = m ↔
        η (FreeMonoid.ofList w) ∈ rightPrincipal m ∧ η (FreeMonoid.ofList w) ∈ leftPrincipal m
      constructor
      · rintro rfl
        exact ⟨mem_rightPrincipal.mpr ⟨1, mul_one _⟩, mem_leftPrincipal.mpr ⟨1, one_mul _⟩⟩
      · intro hRL
        have hmemH : η (FreeMonoid.ofList w) ∈ greenHClass m := hH.symm ▸ hRL
        exact (hK_triv m hm _ (mem_greenHClass.mp hmemH)).symm
    obtain ⟨rm, hrm⟩ := exists_density_of_isRegular (Language.IsRegular.of_finite_monoid η {m})
    have hrm' : HasDensity fibM rm := hrm
    let seqI : ℕ → Language α := fun n ↦ seqR n ⊓ seqL n
    have hseqI_gd : ∀ n, seqI n ∈ generalisedDefinite α :=
      fun n ↦ (generalisedDefinite_isBoolClosed α).inf_mem (hfR n).1 (hfL n).1
    have hseqI_sub : ∀ n, seqI n ≤ fibM := by
      intro n
      rw [hfib_eq]
      exact inf_le_inf (hfR n).2.1 (hfL n).2.1
    let fI : ℕ → ℝ := fun n ↦
      Classical.choose (exists_density_of_isRegular
        (isRegular_of_mem_generalisedDefinite (hseqI_gd n)))
    have hfI : ∀ n, HasDensity (seqI n) (fI n) := fun n ↦
      Classical.choose_spec
        (exists_density_of_isRegular (isRegular_of_mem_generalisedDefinite (hseqI_gd n)))
    have hgap : ∀ n, rm - fI n ≤ (rR - fR n) + (rL - fL n) := by
      intro n
      have hsub : fibM - seqI n ≤ (preR - seqR n) + (preL - seqL n) := by
        intro w hw
        change w ∈ fibM - seqI n at hw
        change w ∈ (preR - seqR n) + (preL - seqL n)
        rw [hfib_eq] at hw
        simp only [Language.mem_sub, Language.mem_add, mem_inf_lang, seqI] at hw ⊢
        tauto
      have hd_lhs := (hfI n).sdiff (hseqI_sub n) hrm'
      have hd_R := (hfR n).2.2.sdiff (hfR n).2.1 hrR
      have hd_L := (hfL n).2.2.sdiff (hfL n).2.1 hrL
      exact le_of_tendsto_of_tendsto (hasDensity_iff.mp hd_lhs)
        ((hasDensity_iff.mp hd_R).add (hasDensity_iff.mp hd_L))
        (Eventually.of_forall fun k ↦ (densityAvg_mono hsub k).trans (densityAvg_add_le _ _ k))
    refine ⟨seqI, ?_⟩
    rw [convergesFromInner_iff]
    refine ⟨rm, hrm', fI, fun n ↦ ⟨hseqI_gd n, hseqI_sub n, hfI n⟩, ?_⟩
    have h0 : Tendsto (fun n ↦ (rR - fR n) + (rL - fL n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ rR - fR n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := rR)).sub htendR
      have h2 : Tendsto (fun n ↦ rL - fL n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := rL)).sub htendL
      simpa only [add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n ↦ rm - ((rR - fR n) + (rL - fL n))) (h := fun _ ↦ rm)
      (by simpa only [sub_zero] using tendsto_const_nhds.sub h0) tendsto_const_nhds
      (fun n ↦ by linarith [hgap n]) (fun n ↦ (hfI n).mono (hseqI_sub n) hrm')
  · refine ⟨fun _ ↦ 0, ?_⟩
    rw [convergesFromInner_iff]
    exact ⟨0, hasDensity_fiber_zero_of_notMem_kernel η hsurj hm, fun _ ↦ 0,
      fun _ ↦ ⟨(isBoolClosed_iff.mp (generalisedDefinite_isBoolClosed α)).1,
        bot_le, hasDensity_zero⟩, tendsto_const_nhds⟩

/-! ### 3. Theorem 3.1 (`thm:sf`) and Theorem 3.5 (`thm:algsf`) -/

/-- **Theorem 3.1 (`thm:sf`)**: `SF_A` and `GD_A` have the same measuring power:
`Ext(SF_A) = Ext(GD_A)`. -/
theorem ext_starFree_eq_ext_generalisedDefinite (α : Type) [Fintype α] [Nonempty α] :
    ext (starFree α) = ext (generalisedDefinite α) := by
  apply Set.Subset.antisymm
  · have hsub : starFree α ⊆ ext (generalisedDefinite α) := by
      intro L hL
      have ⟨hfin, htriv⟩ := mem_starFree_iff_syntacticMonoid.mp hL
      have hreg : L.IsRegular := (Language.IsRegular.iff_finite_syntacticMonoid L).mpr hfin
      exact mem_ext_gd_of_kernel_isHTrivial hreg fun m _ n hmn ↦ (isHTrivial_iff.mp htriv) m n hmn
    calc
      ext (starFree α) ⊆ ext (ext (generalisedDefinite α)) := ext_mono hsub
      _ = ext (generalisedDefinite α) := ext_idemp (generalisedDefinite α)
  · exact ext_mono generalisedDefinite_subset_starFree

/-- **Theorem 3.5 (`thm:algsf`)**: a regular language `L` is `GD`-measurable (equivalently
`SF`-measurable) if and only if every `H`-class in the kernel of `L.SyntacticMonoid` is trivial. -/
theorem mem_ext_generalisedDefinite_iff_kernel_isHTrivial {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hreg : L.IsRegular) :
    L ∈ ext (generalisedDefinite α) ↔
      ∀ m ∈ kernel L.SyntacticMonoid, ∀ n, GreenH m n → m = n := by
  classical
  refine ⟨?_, mem_ext_gd_of_kernel_isHTrivial hreg⟩
  intro hmeas
  by_contra hnot
  push Not at hnot
  obtain ⟨m₀, hm₀, n₀, hmn₀, hne₀⟩ := hnot
  have _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  let M := L.SyntacticMonoid
  let η := L.homSyntacticMonoid
  let P : Set M := (η ∘ FreeMonoid.ofList) '' L
  have hsurj : Function.Surjective η := homSyntacticMonoid_surjective L
  have hK := isTwoSidedIdeal_iff.mp (kernel_isTwoSidedIdeal M)
  have hn₀_mem : n₀ ∈ kernel M := by
    have h1 : n₀ ∈ rightPrincipal m₀ :=
      ((greenHClass_eq_inter_of_mem_kernel hm₀) ▸ (mem_greenHClass.mpr hmn₀)).1
    obtain ⟨t, rfl⟩ := mem_rightPrincipal.mp h1
    exact (hK.2 m₀ hm₀ t).2
  have hdisj := syntacticImage_disjunctive L m₀ n₀
  have hex_cd : ∃ c d : M, ¬ (c * m₀ * d ∈ P ↔ c * n₀ * d ∈ P) := by
    by_contra hall
    push Not at hall
    exact hne₀ (hdisj hall)
  obtain ⟨c, d, hcd⟩ := hex_cd
  have hex_pair : ∃ m' n' : M, m' ∈ kernel M ∧ GreenH m' n' ∧ m' ∈ P ∧ n' ∉ P := by
    by_cases h1 : c * m₀ * d ∈ P
    · have h2 : c * n₀ * d ∉ P := fun h2 ↦ hcd ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      exact ⟨c * m₀ * d, c * n₀ * d, (hK.2 _ (hK.2 m₀ hm₀ c).1 d).2,
        greenH_mul_of_mem_kernel hm₀ hmn₀ c d, h1, h2⟩
    · have h2 : c * n₀ * d ∈ P := by
        by_contra h2
        exact hcd ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
      exact ⟨c * n₀ * d, c * m₀ * d, (hK.2 _ (hK.2 n₀ hn₀_mem c).1 d).2,
        greenH_mul_of_mem_kernel hn₀_mem (greenH_symm hmn₀) c d, h2, h1⟩
  obtain ⟨m', n', hm', hH', hm'P, hn'P⟩ := hex_pair
  let fibM' : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' {m'}
  have hfib_sub : fibM' ≤ L := by
    intro w hw
    have hw' : η (FreeMonoid.ofList w) = m' := hw
    rw [← syntacticMonoid_recognizes L]
    change η (FreeMonoid.ofList w) ∈ P
    rwa [hw']
  have hps_disj : ∀ u v : List α, ({u} : Language α) * ⊤ * {v} ≤ L →
      Disjoint (({u} : Language α) * ⊤ * {v}) fibM' := by
    intro u v huvL
    rw [disjoint_lang_iff]
    intro z hzu hzm'
    rw [mem_prefixSuffixLang] at hzu
    obtain ⟨w, rfl⟩ := hzu
    have hηz : η (FreeMonoid.ofList (u ++ w ++ v)) = m' := hzm'
    obtain ⟨k, hk_pos, x, hkx⟩ := exists_pow_mul_eq_of_greenH_mem_kernel hm' hH'
    obtain ⟨wx, hwx⟩ := hsurj x
    have hex_t : ∀ j : ℕ, ∃ tj : List α, η (FreeMonoid.ofList (u ++ tj ++ v)) = m' ^ (j + 1) := by
      intro j
      induction j with
      | zero => exact ⟨w, by simpa only [zero_add, pow_one] using hηz⟩
      | succ j ih =>
        obtain ⟨tj, htj⟩ := ih
        refine ⟨tj ++ v ++ u ++ w, ?_⟩
        have hcat : u ++ (tj ++ v ++ u ++ w) ++ v = (u ++ tj ++ v) ++ (u ++ w ++ v) := by
          simp only [List.append_assoc]
        rw [hcat, FreeMonoid.ofList_append, map_mul, htj, hηz, ← pow_succ]
    obtain ⟨tk, htk⟩ := hex_t (k - 1)
    let z' : List α := u ++ (tk ++ v ++ wx.toList ++ u ++ w) ++ v
    have hz'_mem : z' ∈ ({u} : Language α) * ⊤ * {v} :=
      mem_prefixSuffixLang.mpr ⟨tk ++ v ++ wx.toList ++ u ++ w, rfl⟩
    have hz'_L : z' ∈ L := huvL hz'_mem
    have hηz' : η (FreeMonoid.ofList z') = n' := by
      have hcat : z' = (u ++ tk ++ v) ++ wx.toList ++ (u ++ w ++ v) := by
        simp only [z', List.append_assoc]
      rw [hcat, FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul,
        htk, Nat.sub_add_cancel hk_pos]
      change m' ^ k * η wx * η (FreeMonoid.ofList (u ++ w ++ v)) = n'
      rw [hwx, hηz, hkx]
    exact hn'P (hηz' ▸ ⟨z', hz'_L, rfl⟩)
  obtain ⟨rL, hrL⟩ := exists_density_of_isRegular hreg
  obtain ⟨rm', hrm'_pos, hrm'⟩ := exists_pos_density_fiber_of_mem_kernel η hsurj hm'
  have hrm'_fib : HasDensity fibM' rm' := hrm'
  rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hmeas
  obtain ⟨B, hB_gd, U, _, hBL, hLU, rB, rU, hrB, hrU, hdiff⟩ := hmeas rm' hrm'_pos
  obtain ⟨N, hN⟩ := mem_generalisedDefinite_iff_normalForm.mp hB_gd
  obtain ⟨E, F, hE, _, hB_eq⟩ := hasGDNormalForm_iff.mp hN
  have hB_sub : B ≤ (L - fibM') + E := by
    intro w hwB
    change w ∈ B at hwB
    change w ∈ (L - fibM') + E
    rw [Language.mem_add, Language.mem_sub]
    rw [hB_eq, Language.mem_add] at hwB
    rcases hwB with hwE | hwF
    · exact Or.inr hwE
    · left
      refine ⟨hBL (by change w ∈ B; rw [hB_eq, Language.mem_add]; exact Or.inr hwF), ?_⟩
      simp only [Language.mem_iSup] at hwF
      obtain ⟨p, hpF, hwp⟩ := hwF
      have hp_sub : ({p.1} : Language α) * ⊤ * {p.2} ≤ L := by
        intro y hy
        apply hBL
        change y ∈ B
        rw [hB_eq, Language.mem_add]
        right
        simp only [Language.mem_iSup]
        exact ⟨p, hpF, hy⟩
      exact disjoint_lang_iff.mp (hps_disj p.1 p.2 hp_sub) w hwp
  have hE_fin : (E : Set (List α)).Finite :=
    (finite_short_words (2 * N)).subset fun w hw ↦ hE w hw
  have hE_null : HasDensity E 0 := hasDensity_finite hE_fin
  have hLsdiff : HasDensity (L - fibM') (rL - rm') := hrm'_fib.sdiff hfib_sub hrL
  have hrB_le : rB ≤ rL - rm' := by
    refine le_of_tendsto_of_tendsto (hasDensity_iff.mp hrB)
      (by simpa only [add_zero] using (hasDensity_iff.mp hLsdiff).add (hasDensity_iff.mp hE_null))
      (Eventually.of_forall fun n ↦ (densityAvg_mono hB_sub n).trans (densityAvg_add_le _ _ n))
  have hrL_le_rU : rL ≤ rU := hrL.mono hLU hrU
  linarith

/-! ### 4. Section 4: Probabilistic Independence (`lem:ind` and `thm:ind`) -/

/-- **Lemma 4.2 (`lem:ind`)**: any basic generalised definite language `u A* v` and any group
language `K` are probabilistically independent: `δ(u A* v ∩ K) = δ(u A* v) · δ(K)`. -/
theorem hasDensity_prefixSuffix_inf_groupLang {α : Type} [Fintype α] [Nonempty α]
    (u v : List α) {K : Language α} (hK : K ∈ groupLang α) {rL rK : ℝ}
    (hrL : HasDensity (({u} : Language α) * ⊤ * {v}) rL) (hrK : HasDensity K rK) :
    HasDensity ((({u} : Language α) * ⊤ * {v}) ⊓ K) (rL * rK) := by
  classical
  obtain ⟨hfin, hinv⟩ := mem_groupLang_iff_syntacticMonoid.mp hK
  let _ : Group K.SyntacticMonoid := groupOfExistsInv hinv
  let _ : Fintype K.SyntacticMonoid := Fintype.ofFinite K.SyntacticMonoid
  let η : FreeMonoid α →* K.SyntacticMonoid := K.homSyntacticMonoid
  have hsurj : Function.Surjective η := homSyntacticMonoid_surjective K
  let S : Set K.SyntacticMonoid := (η ∘ FreeMonoid.ofList) '' K
  have hK_eq : K = ((η ∘ FreeMonoid.ofList) ⁻¹' S : Language α) :=
    (syntacticMonoid_recognizes K).symm
  let gu : K.SyntacticMonoid := η (FreeMonoid.ofList u)
  let gv : K.SyntacticMonoid := η (FreeMonoid.ofList v)
  let S' : Set K.SyntacticMonoid := {g : K.SyntacticMonoid | gu * g * gv ∈ S}
  let LS' : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' S'
  have hcard_eq : Nat.card S' = Nat.card S := by
    let e : S' ≃ S :=
      { toFun := fun g ↦ ⟨gu * g.1 * gv, g.2⟩
        invFun := fun h ↦ ⟨gu⁻¹ * h.1 * gv⁻¹, by
          change gu * (gu⁻¹ * h.1 * gv⁻¹) * gv ∈ S
          simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one] using h.2⟩
        left_inv := fun g ↦ by
          ext
          simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
        right_inv := fun h ↦ by
          ext
          simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one] }
    exact Nat.card_congr e
  have hK_dens : HasDensity K ((Nat.card S : ℝ) * (Fintype.card K.SyntacticMonoid : ℝ)⁻¹) := by
    have h1 := hasDensity_group_preimage η hsurj S
    rwa [← hK_eq] at h1
  have hrK_eq : rK = (Nat.card S : ℝ) * (Fintype.card K.SyntacticMonoid : ℝ)⁻¹ :=
    hrK.unique hK_dens
  have hS'_dens : HasDensity LS' rK := by
    rw [hrK_eq, ← hcard_eq]
    exact hasDensity_group_preimage η hsurj S'
  have hinf_eq : (({u} : Language α) * ⊤ * {v}) ⊓ K = ({u} : Language α) * LS' * {v} := by
    apply Language.ext
    intro w
    rw [mem_inf_lang, mem_prefixSuffixLang, mem_mul_singleton_mul]
    constructor
    · rintro ⟨⟨y, rfl⟩, hwK⟩
      refine ⟨y, ?_, rfl⟩
      rw [hK_eq] at hwK
      change gu * η (FreeMonoid.ofList y) * gv ∈ S
      have hwK' : η (FreeMonoid.ofList (u ++ y ++ v)) ∈ S := hwK
      simpa only [FreeMonoid.ofList_append, map_mul] using hwK'
    · rintro ⟨y, hyS', rfl⟩
      refine ⟨⟨y, rfl⟩, ?_⟩
      rw [hK_eq]
      change η (FreeMonoid.ofList (u ++ y ++ v)) ∈ S
      rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul]
      exact hyS'
  have hrL_eq : rL = ((Fintype.card α : ℝ) ^ (u.length + v.length))⁻¹ :=
    hrL.unique (hasDensity_prefixSuffix u v)
  rw [hinf_eq, hrL_eq, mul_comm]
  exact hS'_dens.mul_singleton_mul u v

private theorem hasDensity_inf_gd_groupLang {α : Type} [Fintype α] [Nonempty α]
    {M K : Language α} (hM : M ∈ generalisedDefinite α) (hK : K ∈ groupLang α)
    {rM rK : ℝ} (hrM : HasDensity M rM) (hrK : HasDensity K rK) :
    HasDensity (M ⊓ K) (rM * rK) := by
  classical
  obtain ⟨N, hN⟩ := mem_generalisedDefinite_iff_normalForm.mp hM
  obtain ⟨E, F, hE, hF, hM_eq⟩ := hasGDNormalForm_iff.mp hN
  have hF_fin : F.Finite := by
    refine ((finite_short_words (N + 1)).prod (finite_short_words (N + 1))).subset fun p hp ↦ ?_
    exact ⟨Nat.lt_succ_of_le (le_of_eq (hF p hp).1), Nat.lt_succ_of_le (le_of_eq (hF p hp).2)⟩
  let Ff : Finset (List α × List α) := hF_fin.toFinset
  let ps : List α × List α → Language α := fun p ↦ ({p.1} : Language α) * ⊤ * {p.2}
  have hps_disj : (Ff : Set (List α × List α)).PairwiseDisjoint ps := by
    intro p hp q hq hne
    change Disjoint (ps p) (ps q)
    rw [disjoint_lang_iff]
    intro w hwp hwq
    rw [mem_prefixSuffixLang] at hwp hwq
    obtain ⟨y₁, hy₁⟩ := hwp
    obtain ⟨y₂, hy₂⟩ := hwq
    have hp_len := hF p (hF_fin.mem_toFinset.mp hp)
    have hq_len := hF q (hF_fin.mem_toFinset.mp hq)
    have h1 : p.1 = q.1 := by
      have ha : w.take N = p.1 := by
        rw [← hy₁, List.append_assoc, ← hp_len.1, List.take_left]
      have hb : w.take N = q.1 := by
        rw [← hy₂, List.append_assoc, ← hq_len.1, List.take_left]
      exact ha.symm.trans hb
    have h2 : p.2 = q.2 := by
      have ha : w.drop (w.length - N) = p.2 := by
        rw [← hy₁]
        have hlen : (p.1 ++ y₁ ++ p.2).length - N = (p.1 ++ y₁).length := by
          simp only [List.length_append, hp_len.2]
          omega
        rw [hlen, List.drop_left]
      have hb : w.drop (w.length - N) = q.2 := by
        rw [← hy₂]
        have hlen : (q.1 ++ y₂ ++ q.2).length - N = (q.1 ++ y₂).length := by
          simp only [List.length_append, hq_len.2]
          omega
        rw [hlen, List.drop_left]
      exact ha.symm.trans hb
    exact hne (Prod.ext h1 h2)
  have hM_fin : M = E + ⨆ p ∈ Ff, ps p := by
    rw [hM_eq]
    apply Language.ext
    intro w
    simp only [Language.mem_add, Language.mem_iSup, Ff, Set.Finite.mem_toFinset]
    rfl
  have hE_disj : Disjoint E (⨆ p ∈ Ff, ps p) := by
    rw [disjoint_lang_iff]
    intro w hwE hwF
    have hlt := hE w hwE
    simp only [Language.mem_iSup] at hwF
    obtain ⟨p, hp, hwp⟩ := hwF
    rw [mem_prefixSuffixLang] at hwp
    obtain ⟨y, rfl⟩ := hwp
    have hp_len := hF p (hF_fin.mem_toFinset.mp hp)
    simp only [List.length_append, hp_len.1, hp_len.2] at hlt
    omega
  have hE_fin : (E : Set (List α)).Finite := (finite_short_words (2 * N)).subset hE
  let c : List α × List α → ℝ := fun p ↦ ((Fintype.card α : ℝ) ^ (p.1.length + p.2.length))⁻¹
  have hsup_dens : HasDensity (⨆ p ∈ Ff, ps p) (∑ p ∈ Ff, c p) :=
    HasDensity.biSup_disjoint Ff hps_disj fun p _ ↦ hasDensity_prefixSuffix p.1 p.2
  have hM_dens_sum : HasDensity M (∑ p ∈ Ff, c p) := by
    rw [hM_fin]
    simpa only [zero_add] using (hasDensity_finite hE_fin).add_disjoint hE_disj hsup_dens
  have hrM_eq : rM = ∑ p ∈ Ff, c p := hrM.unique hM_dens_sum
  have hMK_eq : M ⊓ K = (E ⊓ K) + ⨆ p ∈ Ff, (ps p ⊓ K) := by
    rw [hM_fin]
    apply Language.ext
    intro w
    simp only [mem_inf_lang, Language.mem_add, Language.mem_iSup]
    tauto
  have hEK_fin : ((E ⊓ K : Language α) : Set (List α)).Finite :=
    hE_fin.subset fun _ hw ↦ hw.1
  have hEK_disj : Disjoint (E ⊓ K) (⨆ p ∈ Ff, (ps p ⊓ K)) := by
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    simp only [Language.mem_iSup] at hw2
    obtain ⟨p, hp, hwp, _⟩ := hw2
    exact disjoint_lang_iff.mp hE_disj w hw1.1
      (by simp only [Language.mem_iSup]; exact ⟨p, hp, hwp⟩)
  have hpsK_disj : (Ff : Set (List α × List α)).PairwiseDisjoint (fun p ↦ ps p ⊓ K) := by
    intro p hp q hq hne
    change Disjoint (ps p ⊓ K) (ps q ⊓ K)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact disjoint_lang_iff.mp (hps_disj hp hq hne) w hw1.1 hw2.1
  have hsupK_dens : HasDensity (⨆ p ∈ Ff, (ps p ⊓ K)) (∑ p ∈ Ff, c p * rK) :=
    HasDensity.biSup_disjoint Ff hpsK_disj fun p _ ↦
      hasDensity_prefixSuffix_inf_groupLang p.1 p.2 hK (hasDensity_prefixSuffix p.1 p.2) hrK
  rw [hMK_eq, hrM_eq, Finset.sum_mul]
  simpa only [zero_add] using (hasDensity_finite hEK_fin).add_disjoint hEK_disj hsupK_dens

/-- **Theorem 4.1 (`thm:ind`)**: any star-free language `L` and any group language `K` are
probabilistically independent: `δ(L ∩ K) = δ(L) · δ(K)`. -/
theorem hasDensity_inf_starFree_groupLang {α : Type} [Fintype α] [Nonempty α]
    {L K : Language α} (hL : L ∈ starFree α) (hK : K ∈ groupLang α)
    {rL rK : ℝ} (hrL : HasDensity L rL) (hrK : HasDensity K rK) :
    HasDensity (L ⊓ K) (rL * rK) := by
  have hreg_L : L.IsRegular := isRegular_of_mem_starFree hL
  have hreg_K : K.IsRegular := isRegular_of_mem_groupLang hK
  have hreg_LK : (L ⊓ K).IsRegular := by
    have _ : Finite L.SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg_L
    have _ : Finite K.SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid K).mp hreg_K
    have hrec_L : Recognizes L.SyntacticMonoid L :=
      recognizes_iff.mpr ⟨L.homSyntacticMonoid,
        (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L, syntacticMonoid_recognizes L⟩
    have hrec_K : Recognizes K.SyntacticMonoid K :=
      recognizes_iff.mpr ⟨K.homSyntacticMonoid,
        (K.homSyntacticMonoid ∘ FreeMonoid.ofList) '' K, syntacticMonoid_recognizes K⟩
    have hinf_eq : L ⊓ K = (Lᶜ + Kᶜ)ᶜ := by
      apply Language.ext
      intro w
      simp only [mem_inf_lang, mem_compl_lang, Language.mem_add]
      tauto
    rw [hinf_eq]
    exact isRegular_of_recognizes
      (recognizes_compl (recognizes_add (recognizes_compl hrec_L) (recognizes_compl hrec_K)))
  obtain ⟨rLK, hrLK⟩ := exists_density_of_isRegular hreg_LK
  have hL_gd : L ∈ ext (generalisedDefinite α) := by
    rw [← ext_starFree_eq_ext_generalisedDefinite α]
    exact ext_extensive_of_regular (fun _ h ↦ isRegular_of_mem_starFree h) hL
  have heq : rLK = rL * rK := by
    by_contra hne
    set ε := |rLK - rL * rK|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hL_gd
    obtain ⟨M₁, hM₁, M₂, hM₂, hM₁L, hLM₂, r₁, r₂, hr₁, hr₂, hdiff⟩ := hL_gd ε hε
    have h1 := hasDensity_inf_gd_groupLang hM₁ hK hr₁ hrK
    have h2 := hasDensity_inf_gd_groupLang hM₂ hK hr₂ hrK
    have hlo : r₁ * rK ≤ rLK := h1.mono (inf_le_inf_right K hM₁L) hrLK
    have hhi : rLK ≤ r₂ * rK := hrLK.mono (inf_le_inf_right K hLM₂) h2
    have hr₁_le : r₁ ≤ rL := hr₁.mono hM₁L hrL
    have hrL_le : rL ≤ r₂ := hrL.mono hLM₂ hr₂
    have hrK_0 : 0 ≤ rK := hrK.nonneg
    have hrK_1 : rK ≤ 1 := hrK.le_one
    have hlo' : r₁ * rK ≤ rL * rK := mul_le_mul_of_nonneg_right hr₁_le hrK_0
    have hhi' : rL * rK ≤ r₂ * rK := mul_le_mul_of_nonneg_right hrL_le hrK_0
    have hspan : (r₂ - r₁) * rK ≤ r₂ - r₁ := by
      have hnonneg : 0 ≤ r₂ - r₁ := by linarith
      nlinarith
    have habs : |rLK - rL * rK| ≤ (r₂ - r₁) * rK := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  rwa [← heq]

/-- **Theorem 4.1 (`thm:ind`, existence form)**: for any star-free language `L` and group language
`K`, the densities `rL`, `rK` exist and `L ⊓ K` has density `rL * rK`. -/
theorem exists_hasDensity_inf_starFree_groupLang {α : Type} [Fintype α] [Nonempty α]
    {L K : Language α} (hL : L ∈ starFree α) (hK : K ∈ groupLang α) :
    ∃ rL rK : ℝ, HasDensity L rL ∧ HasDensity K rK ∧ HasDensity (L ⊓ K) (rL * rK) := by
  obtain ⟨rL, hrL⟩ := exists_density_of_isRegular (isRegular_of_mem_starFree hL)
  obtain ⟨rK, hrK⟩ := exists_density_of_isRegular (isRegular_of_mem_groupLang hK)
  exact ⟨rL, rK, hrL, hrK, hasDensity_inf_starFree_groupLang hL hK hrL hrK⟩

end Papers.arxiv_2506_14134
