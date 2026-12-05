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

public import Papers.arxiv_2506_14134.Defs
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density, Group Density, Forbidden Words, and Kernel Fibers (arXiv:2506.14134)

This module proves the measure-theoretic foundations of Section 2.1 of Sin'ya and Yuyama,
*Measure-Theoretic Aspects of Star-Free and Group Languages* (`arXiv:2506.14134`):

- **Example 2.2 (`ex:density`)**: every regular language has a rational density (proved via
  rank-nullity on the rational DFA transition matrix), and the infinite monkey theorem
  (`δ_A(A* w A*) = 1`).
- **Lemma 2.3 (`lem:density`)**: finite additivity and scaling `δ_A(uLv) = δ_A(L) · |A|^{-|uv|}`.
- **Lemma 2.4 (`lem:groupdensity`)**: uniform density `|G|^{-1}` of fibers of a surjective
  morphism onto a finite group `G`.
- **Lemma 2.5 (`lem:zero`)**: a regular language is null iff it has a forbidden word.
- **Remark 2.6 (`rem:kernel`)**: fibers outside the kernel of a finite monoid are null, the
  kernel preimage is co-null, and every kernel fiber has strictly positive density.
-/

public section

namespace Papers.arxiv_2506_14134

open Filter Topology
open scoped Matrix

/-! ### 1. Basic properties of `lengthFreq` and Lemma 2.3 (`lem:density`) -/

/-- Membership characterization for `u L v`. -/
theorem mem_mul_singleton_mul {α : Type} {u v w : List α} {L : Language α} :
    w ∈ ({u} : Language α) * L * {v} ↔ ∃ y ∈ L, u ++ y ++ v = w := by
  constructor
  · intro hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨x, hx, b, hb, rfl⟩
    rw [Language.mem_mul] at hx
    rcases hx with ⟨a, ha, y, hy, rfl⟩
    rw [Language.mem_singleton] at ha hb
    subst ha hb
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact Language.append_mem_mul
      (Language.append_mem_mul ((Language.mem_singleton u u).mpr rfl) hy)
      ((Language.mem_singleton v v).mpr rfl)

/-- `lengthFreq 0 k = 0`. -/
theorem lengthFreq_zero {α : Type} [Fintype α] (k : ℕ) :
    lengthFreq (0 : Language α) k = 0 := by
  classical
  rw [lengthFreq_eq]
  simp [Language.notMem_zero]

/-- The empty language has density `0`. -/
theorem hasDensity_zero {α : Type} [Fintype α] : HasDensity (0 : Language α) 0 := by
  rw [hasDensity_iff]
  have h : densityAvg (0 : Language α) = fun _ ↦ 0 := by
    ext n
    simp [densityAvg_eq, lengthFreq_zero]
  rw [h]
  exact tendsto_const_nhds

/-- `lengthFreq ⊤ k = 1` for a nonempty finite alphabet. -/
theorem lengthFreq_top {α : Type} [Fintype α] [Nonempty α] (k : ℕ) :
    lengthFreq (⊤ : Language α) k = 1 := by
  classical
  rw [lengthFreq_eq]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := by positivity
  have hfilt : (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ (⊤ : Language α)) =
      Finset.univ := by
    ext w
    simp [mem_top_lang]
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_self hpos.ne']

/-- The full language `A*` has density `1`. -/
theorem hasDensity_top {α : Type} [Fintype α] [Nonempty α] : HasDensity (⊤ : Language α) 1 := by
  rw [hasDensity_iff]
  have h : ∀ᶠ n : ℕ in atTop, densityAvg (⊤ : Language α) n = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [densityAvg_eq]
    have hsum : ∑ k ∈ Finset.range n, lengthFreq (⊤ : Language α) k = (n : ℝ) := by
      simp [lengthFreq_top]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  exact tendsto_const_nhds.congr' (h.mono fun _ hx ↦ hx.symm)

/-- Complement identity for `lengthFreq`. -/
theorem lengthFreq_compl {α : Type} [Fintype α] [Nonempty α] (L : Language α) (k : ℕ) :
    lengthFreq Lᶜ k = 1 - lengthFreq L k := by
  classical
  rw [lengthFreq_eq, lengthFreq_eq]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := by positivity
  have hcard :
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ Lᶜ).card +
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L).card =
      Fintype.card (Fin k → α) := by
    have hdisj : Disjoint (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ Lᶜ)
        (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L) := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2
      exact h1 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ Lᶜ) ∪
        (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L) = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_compl_lang]
      tauto
    rw [hunion, Finset.card_univ]
  have hpow : (Fintype.card (Fin k → α) : ℝ) = (Fintype.card α : ℝ) ^ k := by simp
  have hcast :
      ((Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ Lᶜ).card : ℝ) +
      ((Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L).card : ℝ) =
      (Fintype.card α : ℝ) ^ k := by
    rw [← hpow]
    exact_mod_cast hcard
  have hne := hpos.ne'
  field_simp [hne]
  linarith

/-- Density of the complement: `δ(Lᶜ) = 1 - δ(L)`. -/
theorem HasDensity.compl {α : Type} [Fintype α] [Nonempty α] {L : Language α} {r : ℝ}
    (hL : HasDensity L r) : HasDensity Lᶜ (1 - r) := by
  rw [hasDensity_iff] at hL ⊢
  have h : ∀ᶠ n : ℕ in atTop, densityAvg Lᶜ n = 1 - densityAvg L n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [densityAvg_eq, densityAvg_eq]
    have hsum : ∑ k ∈ Finset.range n, lengthFreq Lᶜ k =
        (n : ℝ) - ∑ k ∈ Finset.range n, lengthFreq L k := by
      simp [lengthFreq_compl, Finset.sum_sub_distrib]
    rw [hsum, mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  exact (tendsto_const_nhds.sub hL).congr' (h.mono fun _ hx ↦ hx.symm)

/-- Additivity of `lengthFreq` on disjoint languages. -/
theorem lengthFreq_add_disjoint {α : Type} [Fintype α] {K L : Language α}
    (hdisj : Disjoint K L) (k : ℕ) :
    lengthFreq (K + L) k = lengthFreq K k + lengthFreq L k := by
  classical
  rw [lengthFreq_eq, lengthFreq_eq, lengthFreq_eq, ← add_div]
  congr 1
  have hfilt :
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ K + L) =
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ K) ∪
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Language.mem_add]
  have hd : Disjoint (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ K)
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L) := by
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    exact disjoint_lang_iff.mp hdisj _ h1 h2
  rw [hfilt, Finset.card_union_of_disjoint hd, Nat.cast_add]

/-- Subadditivity of `lengthFreq` on unions. -/
theorem lengthFreq_add_le {α : Type} [Fintype α] (K L : Language α) (k : ℕ) :
    lengthFreq (K + L) k ≤ lengthFreq K k + lengthFreq L k := by
  classical
  rw [lengthFreq_eq, lengthFreq_eq, lengthFreq_eq, ← add_div]
  gcongr
  have hfilt :
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ K + L) =
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ K) ∪
      (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Language.mem_add]
  rw [hfilt]
  exact_mod_cast Finset.card_union_le _ _

/-- **Lemma 2.3(2) (`lem:density`)**: finite additivity of density for disjoint languages. -/
theorem HasDensity.add_disjoint {α : Type} [Fintype α] {K L : Language α} {r s : ℝ}
    (hdisj : Disjoint K L) (hK : HasDensity K r) (hL : HasDensity L s) :
    HasDensity (K + L) (r + s) := by
  rw [hasDensity_iff] at hK hL ⊢
  have h : densityAvg (K + L) = fun n ↦ densityAvg K n + densityAvg L n := by
    ext n
    simp [densityAvg_eq, lengthFreq_add_disjoint hdisj, Finset.sum_add_distrib, mul_add]
  rw [h]
  exact hK.add hL

/-- **Lemma 2.3(1) (`lem:density`)**: `δ(L \ K) = δ(L) - δ(K)` when `K ⊆ L`. -/
theorem HasDensity.sdiff {α : Type} [Fintype α] {K L : Language α} {r s : ℝ}
    (hKL : K ≤ L) (hK : HasDensity K r) (hL : HasDensity L s) :
    HasDensity (L - K) (s - r) := by
  have hdisj : Disjoint (L - K) K := by
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact ((Language.mem_sub L K w).mp hw1).2 hw2
  have hunion : (L - K) + K = L := by
    ext w
    simp only [Language.mem_add, Language.mem_sub]
    constructor
    · rintro (⟨hwL, _⟩ | hwK)
      · exact hwL
      · exact hKL hwK
    · intro hwL
      by_cases hwK : w ∈ K
      · exact Or.inr hwK
      · exact Or.inl ⟨hwL, hwK⟩
  rw [hasDensity_iff] at hK hL ⊢
  have h : densityAvg (L - K) = fun n ↦ densityAvg L n - densityAvg K n := by
    ext n
    have hadd := lengthFreq_add_disjoint hdisj
    have h1 : densityAvg ((L - K) + K) n = densityAvg (L - K) n + densityAvg K n := by
      simp [densityAvg_eq, hadd, Finset.sum_add_distrib, mul_add]
    rw [hunion] at h1
    linarith
  rw [h]
  exact hL.sub hK

/-- Finite additivity of density over a `Finset` of pairwise disjoint languages. -/
theorem HasDensity.biSup_disjoint {α : Type} [Fintype α] {ι : Type*} (s : Finset ι)
    {f : ι → Language α} {r : ι → ℝ}
    (hdisj : (s : Set ι).PairwiseDisjoint f)
    (hf : ∀ i ∈ s, HasDensity (f i) (r i)) :
    HasDensity (⨆ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⨆ i ∈ (∅ : Finset ι), f i) = (0 : Language α) := by
      ext w
      simp only [Language.mem_iSup, Finset.notMem_empty, IsEmpty.exists_iff, exists_false,
        Language.notMem_zero]
    rw [h0, Finset.sum_empty]
    exact hasDensity_zero
  | @insert a t hat ih =>
    have hstep : (⨆ i ∈ insert a t, f i) = f a + (⨆ i ∈ t, f i) := by
      ext w
      simp only [Language.mem_iSup, Finset.mem_insert, Language.mem_add]
      constructor
      · rintro ⟨i, rfl | hit, hwi⟩
        · exact Or.inl hwi
        · exact Or.inr ⟨i, hit, hwi⟩
      · rintro (hwa | ⟨i, hit, hwi⟩)
        · exact ⟨a, Or.inl rfl, hwa⟩
        · exact ⟨i, Or.inr hit, hwi⟩
    rw [hstep, Finset.sum_insert hat]
    have hd : Disjoint (f a) (⨆ i ∈ t, f i) := by
      rw [disjoint_lang_iff]
      intro w hwa hwt
      simp only [Language.mem_iSup] at hwt
      rcases hwt with ⟨i, hit, hwi⟩
      have hne : a ≠ i := fun heq ↦ hat (heq ▸ hit)
      exact disjoint_lang_iff.mp
        (hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hit) hne) _ hwa hwi
    exact (hf a (Finset.mem_insert_self a t)).add_disjoint hd
      (ih (hdisj.subset (Finset.subset_insert a t))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Any subset of a null language is null. -/
theorem hasDensity_zero_of_subset {α : Type} [Fintype α] {K L : Language α}
    (hKL : K ≤ L) (hL : HasDensity L 0) : HasDensity K 0 := by
  rw [hasDensity_iff] at hL ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL
    (densityAvg_nonneg K) (densityAvg_mono hKL)

/-- Any superset of a co-null language is co-null. -/
theorem hasDensity_one_of_superset {α : Type} [Fintype α] [Nonempty α] {L M : Language α}
    (hLM : L ≤ M) (hL : HasDensity L 1) : HasDensity M 1 := by
  rw [hasDensity_iff] at hL ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
    (densityAvg_mono hLM) (densityAvg_le_one M)

/-- Subadditivity of `densityAvg` on binary unions. -/
theorem densityAvg_add_le {α : Type} [Fintype α] (K L : Language α) (n : ℕ) :
    densityAvg (K + L) n ≤ densityAvg K n + densityAvg L n := by
  rw [densityAvg_eq, densityAvg_eq, densityAvg_eq, ← mul_add, ← Finset.sum_add_distrib]
  gcongr with k _
  exact lengthFreq_add_le K L k

/-- Subadditivity of `HasDensity` on binary unions. -/
theorem HasDensity.add_le {α : Type} [Fintype α] {K L : Language α} {r s t : ℝ}
    (hK : HasDensity K r) (hL : HasDensity L s) (hKL : HasDensity (K + L) t) :
    t ≤ r + s :=
  le_of_tendsto_of_tendsto (hasDensity_iff.mp hKL)
    ((hasDensity_iff.mp hK).add (hasDensity_iff.mp hL))
    (Eventually.of_forall (densityAvg_add_le K L))

/-- Every finite language has density `0`. -/
theorem hasDensity_finite {α : Type} [Fintype α] {L : Language α}
    (hL : (L : Set (List α)).Finite) : HasDensity L 0 := by
  classical
  let s : Finset (List α) := hL.toFinset
  let N : ℕ := s.sup List.length + 1
  have hfreq0 : ∀ k ≥ N, lengthFreq L k = 0 := by
    intro k hk
    rw [lengthFreq_eq]
    have hempty : (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hmem
      have hws : List.ofFn w ∈ s := hL.mem_toFinset.mpr hmem
      have hle : (List.ofFn w).length ≤ s.sup List.length := Finset.le_sup (f := List.length) hws
      simp only [List.length_ofFn] at hle
      omega
    simp [hempty]
  have htend_freq : Tendsto (lengthFreq L) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := N) hfreq0
  rw [hasDensity_iff, densityAvg_fun_eq]
  exact htend_freq.cesaro

/-- Shifted length frequency formula for `u L v`. -/
theorem lengthFreq_mul_singleton_mul_add {α : Type} [Fintype α]
    (u v : List α) (L : Language α) (j : ℕ) :
    lengthFreq (({u} : Language α) * L * {v}) (j + (u.length + v.length)) =
      lengthFreq L j * ((Fintype.card α : ℝ) ^ (u.length + v.length))⁻¹ := by
  classical
  rw [lengthFreq_eq, lengthFreq_eq]
  have hcard_eq :
      (Finset.univ.filter fun w : Fin (j + (u.length + v.length)) → α ↦
        List.ofFn w ∈ ({u} : Language α) * L * {v}).card =
      (Finset.univ.filter fun y : Fin j → α ↦ List.ofFn y ∈ L).card := by
    let emb : (Fin j → α) → (Fin (j + (u.length + v.length)) → α) :=
      fun y i ↦ (u ++ List.ofFn y ++ v).get (i.cast (by simp; omega))
    have hofFn : ∀ y : Fin j → α, List.ofFn (emb y) = u ++ List.ofFn y ++ v := by
      intro y
      apply List.ext_getElem
      · simp
        omega
      · intro n hn1 hn2
        simp [emb]
    have hinj : Function.Injective emb := by
      intro y₁ y₂ heq
      have hlist : u ++ List.ofFn y₁ ++ v = u ++ List.ofFn y₂ ++ v := by
        rw [← hofFn y₁, ← hofFn y₂, heq]
      have hmid : List.ofFn y₁ = List.ofFn y₂ :=
        List.append_cancel_left (List.append_cancel_right hlist)
      funext i
      have hget := congrArg (fun l : List α ↦ l[i.1]?) hmid
      simpa using hget
    symm
    refine Finset.card_bij (fun y _ ↦ emb y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hofFn y, mem_mul_singleton_mul]
      exact ⟨List.ofFn y, hy, rfl⟩
    · intro y₁ _ y₂ _ heq
      exact hinj heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mul_singleton_mul] at hw
      rcases hw with ⟨y, hy, hxw⟩
      have hylen : y.length = j := by
        have hlen := congrArg List.length hxw
        simp only [List.length_append, List.length_ofFn] at hlen
        omega
      let yf : Fin j → α := fun i ↦ y[i.1]'(by omega)
      have hyf : List.ofFn yf = y := by
        apply List.ext_getElem
        · simp [hylen]
        · intro n hn1 hn2
          simp [yf]
      refine ⟨yf, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hyf]
        exact hy
      · funext i
        have hget := congrArg (fun l : List α ↦ l[i.1]?) (hofFn yf)
        have hget2 := congrArg (fun l : List α ↦ l[i.1]?) hxw
        rw [hyf] at hget
        have hget3 : (List.ofFn (emb yf))[i.1]? = (List.ofFn w)[i.1]? := hget.trans hget2
        simpa using hget3
  rw [hcard_eq, pow_add, div_mul_eq_div_div, div_eq_mul_inv]

/-- `lengthFreq (u L v) k = 0` for `k < |u| + |v|`. -/
theorem lengthFreq_mul_singleton_mul_lt {α : Type} [Fintype α]
    (u v : List α) (L : Language α) {k : ℕ} (hk : k < u.length + v.length) :
    lengthFreq (({u} : Language α) * L * {v}) k = 0 := by
  classical
  rw [lengthFreq_eq]
  have hempty : (Finset.univ.filter fun w : Fin k → α ↦
      List.ofFn w ∈ ({u} : Language α) * L * {v}) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hw
    obtain ⟨y, _, hxw⟩ := mem_mul_singleton_mul.mp hw
    have hlen := congrArg List.length hxw
    simp only [List.length_append, List.length_ofFn] at hlen
    omega
  simp [hempty]

/-- **Lemma 2.3(3) (`lem:density`)**: `δ_A(uLv) = δ_A(L) · |A|^{-|uv|}`. -/
theorem HasDensity.mul_singleton_mul {α : Type} [Fintype α]
    {L : Language α} {r : ℝ} (hL : HasDensity L r) (u v : List α) :
    HasDensity (({u} : Language α) * L * {v})
      (r * ((Fintype.card α : ℝ) ^ (u.length + v.length))⁻¹) := by
  set d := u.length + v.length
  set c : ℝ := ((Fintype.card α : ℝ) ^ d)⁻¹
  have hformula : ∀ n : ℕ, d ≤ n →
      densityAvg (({u} : Language α) * L * {v}) n =
        (((n - d : ℕ) : ℝ) / (n : ℝ)) * densityAvg L (n - d) * c := by
    intro n hn
    rw [densityAvg_eq, densityAvg_eq]
    have hsplit : ∑ k ∈ Finset.range n, lengthFreq (({u} : Language α) * L * {v}) k =
        ∑ j ∈ Finset.range (n - d), lengthFreq L j * c := by
      have hr : n = d + (n - d) := (Nat.add_sub_of_le hn).symm
      conv_lhs => rw [hr, Finset.sum_range_add]
      have hzero : ∑ k ∈ Finset.range d, lengthFreq (({u} : Language α) * L * {v}) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          lengthFreq_mul_singleton_mul_lt u v L (Finset.mem_range.mp hk)
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_comm]
      exact lengthFreq_mul_singleton_mul_add u v L j
    rw [hsplit, ← Finset.sum_mul]
    by_cases hnd : n - d = 0
    · simp [hnd]
    · have hnd_ne : ((n - d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnd
      field_simp [hnd_ne]
  have hratio : Tendsto (fun n : ℕ ↦ ((n - d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hev : ∀ᶠ n : ℕ in atTop, ((n - d : ℕ) : ℝ) / (n : ℝ) = 1 - (d : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (max d 1)] with n hn
      have hd : d ≤ n := le_trans (le_max_left d 1) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right d 1) hn
      rw [Nat.cast_sub hd, sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
    have ht0 : Tendsto (fun n : ℕ ↦ (d : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (d : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ht0
    rw [sub_zero] at h1
    exact h1.congr' (hev.mono fun _ hx ↦ hx.symm)
  have hsub : Tendsto (fun n : ℕ ↦ n - d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + d, fun a ha ↦ by omega⟩
  have hshift : Tendsto (fun n : ℕ ↦ densityAvg L (n - d)) atTop (𝓝 r) :=
    (hasDensity_iff.mp hL).comp hsub
  have hprod : Tendsto (fun n : ℕ ↦ (((n - d : ℕ) : ℝ) / (n : ℝ)) * densityAvg L (n - d) * c)
      atTop (𝓝 (1 * r * c)) :=
    (hratio.mul hshift).mul tendsto_const_nhds
  rw [one_mul] at hprod
  rw [hasDensity_iff]
  exact hprod.congr' ((eventually_ge_atTop d).mono fun n hn ↦ (hformula n hn).symm)

/-- Density of `u A* v` is `|A|^{-(|u| + |v|)}`. -/
theorem hasDensity_prefixSuffix {α : Type} [Fintype α] [Nonempty α] (u v : List α) :
    HasDensity (({u} : Language α) * ⊤ * {v})
      (((Fintype.card α : ℝ) ^ (u.length + v.length))⁻¹) := by
  simpa only [one_mul] using (hasDensity_top (α := α)).mul_singleton_mul u v

/-! ### 2. Example 2.2 (`ex:density`): Rational density of regular languages & Infinite Monkey -/

/-- Matrix-vector product for the rational DFA transition matrix. -/
private def dfaTransitionMatrix {α σ : Type} [Fintype α] [DecidableEq σ]
    (M : DFA α σ) : Matrix σ σ ℚ :=
  Matrix.of fun q q' ↦
    ((Finset.univ.filter fun a : α ↦ M.step q a = q').card : ℚ) / (Fintype.card α : ℚ)

private theorem dfaTransitionMatrix_mem_rowStochastic {α σ : Type} [Fintype α] [Nonempty α]
    [Fintype σ] [DecidableEq σ] (M : DFA α σ) :
    dfaTransitionMatrix M ∈ Matrix.rowStochastic ℚ σ := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun q q' ↦ by simp only [dfaTransitionMatrix, Matrix.of_apply]; positivity, fun q ↦ ?_⟩
  simp only [dfaTransitionMatrix, Matrix.of_apply, ← Finset.sum_div]
  have hcard : ∑ q' : σ, (Finset.univ.filter fun a : α ↦ M.step q a = q').card =
      Fintype.card α := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
      (t := (Finset.univ : Finset σ)) (f := fun a ↦ M.step q a)
      (fun a _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ] using h.symm
  have hne : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_sum, hcard, div_self hne]

private theorem dfaTransitionMatrix_mulVec {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (v : σ → ℚ) (q : σ) :
    (dfaTransitionMatrix M *ᵥ v) q = (∑ a : α, v (M.step q a)) / (Fintype.card α : ℚ) := by
  simp only [Matrix.mulVec, dotProduct, dfaTransitionMatrix, Matrix.of_apply, div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1
  have h1 : ∀ q' : σ,
      ((Finset.univ.filter fun a : α ↦ M.step q a = q').card : ℚ) * v q' =
      ∑ a ∈ Finset.univ.filter (fun a : α ↦ M.step q a = q'), v (M.step q a) := by
    intro q'
    have hconst : ∑ a ∈ Finset.univ.filter (fun a : α ↦ M.step q a = q'), v (M.step q a) =
        ∑ _a ∈ Finset.univ.filter (fun a : α ↦ M.step q a = q'), v q' :=
      Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private theorem dfaTransitionMatrix_pow_mulVec_accept {α σ : Type} [Fintype α]
    [Fintype σ] [DecidableEq σ] (M : DFA α σ) [DecidablePred (· ∈ M.accept)] :
    let f : σ → ℚ := fun q ↦ if q ∈ M.accept then 1 else 0
    ∀ (k : ℕ) (q : σ),
      ((dfaTransitionMatrix M ^ k) *ᵥ f) q =
        (((Finset.univ.filter fun w : Fin k → α ↦
          M.evalFrom q (List.ofFn w) ∈ M.accept).card : ℚ) /
            ((Fintype.card α : ℚ) ^ k)) := by
  intro f k
  induction k with
  | zero =>
    intro q
    simp only [pow_zero, Matrix.one_mulVec, pow_zero, div_one]
    by_cases hq : q ∈ M.accept
    · simp [f, hq]
    · simp [f, hq]
  | succ k ih =>
    intro q
    rw [pow_succ', ← Matrix.mulVec_mulVec, dfaTransitionMatrix_mulVec]
    simp_rw [ih, ← Finset.sum_div, div_div, ← pow_succ]
    congr 1
    have hcard :
        ∑ a : α, (Finset.univ.filter fun w : Fin k → α ↦
          M.evalFrom (M.step q a) (List.ofFn w) ∈ M.accept).card =
        (Finset.univ.filter fun w : Fin (k + 1) → α ↦
          M.evalFrom q (List.ofFn w) ∈ M.accept).card := by
      have hbi :
          (Finset.univ.filter fun p : α × (Fin k → α) ↦
            M.evalFrom (M.step q p.1) (List.ofFn p.2) ∈ M.accept).card =
          (Finset.univ.filter fun w : Fin (k + 1) → α ↦
            M.evalFrom q (List.ofFn w) ∈ M.accept).card := by
        refine Finset.card_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [List.ofFn_succ, Fin.cons_zero]
          simpa only [Fin.cons_succ, DFA.evalFrom_cons] using hp
        · intro p₁ _ p₂ _ heq
          have h0 : p₁.1 = p₂.1 := by
            have := congrFun heq 0
            simpa using this
          have htail : p₁.2 = p₂.2 := by
            funext i
            have := congrFun heq i.succ
            simpa using this
          exact Prod.ext h0 htail
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨(w 0, fun i ↦ w i.succ), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [List.ofFn_succ] at hw
            simpa only [DFA.evalFrom_cons] using hw
          · funext i
            exact Fin.cases (by simp) (fun j ↦ by simp) i
      rw [← hbi]
      classical
      have hprod :
          (Finset.univ.filter fun p : α × (Fin k → α) ↦
            M.evalFrom (M.step q p.1) (List.ofFn p.2) ∈ M.accept) =
          Finset.univ.biUnion fun a : α ↦
            (Finset.univ.filter fun w : Fin k → α ↦
              M.evalFrom (M.step q a) (List.ofFn w) ∈ M.accept).map
              ⟨fun w ↦ (a, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨a, w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun hmem ↦ ⟨a, w, hmem, rfl⟩,
          fun ⟨_, _, hmem, heq⟩ ↦ (Prod.mk.inj heq).1 ▸ (Prod.mk.inj heq).2 ▸ hmem⟩
      rw [hprod, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_map]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rcases hp1 with ⟨w₁, _, rfl⟩
        rcases hp2 with ⟨w₂, _, hmk⟩
        exact hne (Prod.mk.inj hmk).1.symm
    exact_mod_cast hcard

private theorem rowStochastic_mulVec_abs_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : Matrix σ σ ℚ} (hP : P ∈ Matrix.rowStochastic ℚ σ) (w : σ → ℚ) (q : σ) :
    |(P *ᵥ w) q| ≤ ∑ q' : σ, |w q'| := by
  calc
    |(P *ᵥ w) q| = |∑ q' : σ, P q q' * w q'| := rfl
    _ ≤ ∑ q' : σ, |P q q' * w q'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q' : σ, P q q' * |w q'| := by
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)]
    _ ≤ ∑ q' : σ, 1 * |w q'| := by
      gcongr with q' _
      exact Matrix.le_one_of_mem_rowStochastic hP
    _ = ∑ q' : σ, |w q'| := by simp

private theorem rowStochastic_decompose {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : Matrix σ σ ℚ} (hP : P ∈ Matrix.rowStochastic ℚ σ) (f : σ → ℚ) :
    ∃ (v w : σ → ℚ), P *ᵥ v = v ∧ f = v + (P *ᵥ w - w) := by
  let T : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) := P.mulVecLin
  let S : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) := T - LinearMap.id
  have hdisj : Disjoint (LinearMap.ker S) (LinearMap.range S) := by
    rw [Submodule.disjoint_def]
    intro v hv_ker hv_range
    have hTv : P *ᵥ v = v := by
      have h0 : S v = 0 := LinearMap.mem_ker.mp hv_ker
      change P *ᵥ v - v = 0 at h0
      exact sub_eq_zero.mp h0
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv_range
    have hSw : P *ᵥ w - w = v := hw
    have hpow_eq : ∀ n : ℕ, (P ^ n) *ᵥ w - w = (n : ℚ) • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hPv : ∀ k : ℕ, (P ^ k) *ᵥ v = v := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, hTv]
        calc
          (P ^ (n + 1)) *ᵥ w - w
              = (P ^ n) *ᵥ (P *ᵥ w - w) + ((P ^ n) *ᵥ w - w) := by
                rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
                abel
          _ = (P ^ n) *ᵥ v + (n : ℚ) • v := by rw [hSw, ih]
          _ = v + (n : ℚ) • v := by rw [hPv n]
          _ = ((n + 1 : ℕ) : ℚ) • v := by
                rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
    funext q
    by_contra hvq
    have hpos : 0 < |v q| := abs_pos.mpr hvq
    let M : ℚ := ∑ q' : σ, |w q'|
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * M) / |v q|)
    have hPn : P ^ n ∈ Matrix.rowStochastic ℚ σ := Submonoid.pow_mem _ hP n
    have hbound1 : |((P ^ n) *ᵥ w) q| ≤ M := rowStochastic_mulVec_abs_le hPn w q
    have hbound2 : |w q| ≤ M :=
      Finset.single_le_sum (fun q' _ ↦ abs_nonneg (w q')) (Finset.mem_univ q)
    have hval : ((n : ℚ) * |v q|) = |((P ^ n) *ᵥ w) q - w q| := by
      have hq := congrFun (hpow_eq n) q
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hq
      rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) n)]
    have hle : (n : ℚ) * |v q| ≤ 2 * M := by
      rw [hval]
      calc
        |((P ^ n) *ᵥ w) q - w q| ≤ |((P ^ n) *ᵥ w) q| + |w q| := abs_sub _ _
        _ ≤ M + M := add_le_add hbound1 hbound2
        _ = 2 * M := by ring
    have hgt : 2 * M < (n : ℚ) * |v q| := (div_lt_iff₀ hpos).mp hn
    linarith
  have htop : LinearMap.ker S ⊔ LinearMap.range S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker S) (LinearMap.range S)
    have h2 := LinearMap.finrank_range_add_finrank_ker S
    have hinf : LinearMap.ker S ⊓ LinearMap.range S = ⊥ := disjoint_iff.mp hdisj
    rw [hinf, finrank_bot, add_zero] at h1
    omega
  have hf_mem : f ∈ LinearMap.ker S ⊔ LinearMap.range S := htop.symm ▸ Submodule.mem_top
  obtain ⟨v, hv, u, hu, hvu⟩ := Submodule.mem_sup.mp hf_mem
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hu
  have hTv : P *ᵥ v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  exact ⟨v, w, hTv, hvu.symm⟩

/-- **Example 2.2 (`ex:density`, part 1)**: every regular language over a finite nonempty alphabet
has a rational density. -/
theorem exists_rat_density_of_isRegular {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hL : L.IsRegular) : ∃ q : ℚ, HasDensity L (q : ℝ) := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := Language.isRegular_iff.mp hL
  let P := dfaTransitionMatrix M
  have hP := dfaTransitionMatrix_mem_rowStochastic M
  let f : σ → ℚ := fun q ↦ if q ∈ M.accept then 1 else 0
  obtain ⟨v, w, hPv, hfw⟩ := rowStochastic_decompose hP f
  have hPpow_v : ∀ k : ℕ, (P ^ k) *ᵥ v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hPv]
  have hsum_eq : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((P ^ k) *ᵥ f) M.start =
        (n : ℚ) * v M.start + (((P ^ n) *ᵥ w) M.start - w M.start) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : ((P ^ n) *ᵥ f) M.start =
          v M.start + (((P ^ (n + 1)) *ᵥ w) M.start - ((P ^ n) *ᵥ w) M.start) := by
        have h1 : (P ^ n) *ᵥ f = (P ^ n) *ᵥ v + ((P ^ (n + 1)) *ᵥ w - (P ^ n) *ᵥ w) := by
          rw [hfw, Matrix.mulVec_add, Matrix.mulVec_sub, pow_succ, ← Matrix.mulVec_mulVec]
        have h2 := congrFun h1 M.start
        rw [hPpow_v n] at h2
        simpa only [Pi.add_apply, Pi.sub_apply] using h2
      rw [hterm, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨v M.start, ?_⟩
  rw [hasDensity_iff]
  have hfreq_eq : ∀ k : ℕ, lengthFreq M.accepts k = (((P ^ k) *ᵥ f) M.start : ℝ) := by
    intro k
    have hq := dfaTransitionMatrix_pow_mulVec_accept M k M.start
    rw [lengthFreq_eq, hq]
    push_cast
    rfl
  let B : ℝ := (∑ q' : σ, |w q'| : ℚ)
  have herr_le : ∀ n : ℕ, 1 ≤ n →
      |densityAvg M.accepts n - (v M.start : ℝ)| ≤ (2 * B) / (n : ℝ) := by
    intro n hn
    rw [densityAvg_eq]
    simp_rw [hfreq_eq, ← Rat.cast_sum, hsum_eq n]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast :
        (n : ℝ)⁻¹ * (((n : ℚ) * v M.start + (((P ^ n) *ᵥ w) M.start - w M.start) : ℚ) : ℝ) -
          (v M.start : ℝ) =
        ((((P ^ n) *ᵥ w) M.start - w M.start : ℚ) : ℝ) / (n : ℝ) := by
      push_cast
      field_simp [hne]
      ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [hcast, abs_div, abs_of_pos hn_pos]
    gcongr
    have hPn : P ^ n ∈ Matrix.rowStochastic ℚ σ := Submonoid.pow_mem _ hP n
    have h1 : |((P ^ n) *ᵥ w) M.start| ≤ ∑ q' : σ, |w q'| :=
      rowStochastic_mulVec_abs_le hPn w M.start
    have h2 : |w M.start| ≤ ∑ q' : σ, |w q'| :=
      Finset.single_le_sum (fun q' _ ↦ abs_nonneg (w q')) (Finset.mem_univ M.start)
    have hq : |((P ^ n) *ᵥ w) M.start - w M.start| ≤ 2 * ∑ q' : σ, |w q'| := by
      calc
        |((P ^ n) *ᵥ w) M.start - w M.start| ≤ |((P ^ n) *ᵥ w) M.start| + |w M.start| :=
          abs_sub _ _
        _ ≤ (∑ q' : σ, |w q'|) + (∑ q' : σ, |w q'|) := add_le_add h1 h2
        _ = 2 * ∑ q' : σ, |w q'| := by ring
    dsimp only [B]
    exact_mod_cast hq
  have hzero : Tendsto (fun n : ℕ ↦ (2 * B) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * B)
  have hsub : Tendsto (fun n : ℕ ↦ densityAvg M.accepts n - (v M.start : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [Real.norm_eq_abs] using herr_le n hn
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (v M.start : ℝ)

/-- Every regular language over a finite nonempty alphabet has a real density. -/
theorem exists_density_of_isRegular {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hL : L.IsRegular) : ∃ r : ℝ, HasDensity L r := by
  obtain ⟨q, hq⟩ := exists_rat_density_of_isRegular hL
  exact ⟨(q : ℝ), hq⟩

/-- Pointwise **Infinite Monkey Theorem** (used in Example 2.2 and Lemma 3.3):
`|A^k ∩ A* w A*| / |A^k| → 1` as `k → ∞`. -/
theorem tendsto_lengthFreq_factor_one {α : Type} [Fintype α] [Nonempty α] (w : List α) :
    Tendsto (lengthFreq ((⊤ : Language α) * {w} * ⊤)) atTop (𝓝 1) := by
  classical
  cases hw : w.length with
  | zero =>
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hw_nil
    have htop : ((⊤ : Language α) * {[]} * ⊤) = ⊤ := by
      ext x
      simp only [mem_factorLang, mem_top_lang, iff_true]
      exact ⟨[], x, by simp⟩
    have h1 : lengthFreq (⊤ : Language α) = fun _ ↦ 1 := funext lengthFreq_top
    rw [htop, h1]
    exact tendsto_const_nhds
  | succ m' =>
    set m := m' + 1 with hm_def
    have hm_pos : 0 < m := Nat.succ_pos m'
    let wFn : Fin m → α := fun i ↦ w[i.1]'(by omega)
    have hbound : ∀ k : ℕ,
        lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ) k ≤
          (1 - ((Fintype.card α : ℝ) ^ m)⁻¹) ^ (k / m) := by
      intro k
      set q := k / m
      set r := k % m
      have hqr : q * m + r = k := Nat.div_add_mod' k m
      rw [lengthFreq_eq]
      let T := (Fin q → {b : Fin m → α // b ≠ wFn}) × (Fin r → α)
      let f : {x : Fin k → α // List.ofFn x ∈ ((⊤ : Language α) * {w} * ⊤)ᶜ} → T :=
        fun ⟨x, hx⟩ ↦
          (fun i ↦ ⟨fun j ↦ x ⟨i.1 * m + j.1, by
              have hi := i.2
              have hj := j.2
              have hle : (i.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
              have hadd_lt : i.1 * m + j.1 < (i.1 + 1) * m := by
                rw [Nat.add_mul, one_mul]
                omega
              omega⟩, by
              intro hEq
              apply hx
              change List.ofFn x ∈ (⊤ : Language α) * {w} * ⊤
              rw [mem_factorLang]
              refine ⟨(List.ofFn x).take (i.1 * m), (List.ofFn x).drop ((i.1 + 1) * m), ?_⟩
              have hsub_len : (i.1 + 1) * m ≤ k := by
                have hle : (i.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m i.2
                omega
              have hmid : ((List.ofFn x).drop (i.1 * m)).take m = w := by
                apply List.ext_getElem
                · simp only [List.length_take, List.length_drop, List.length_ofFn, hw]
                  have : i.1 * m + m = (i.1 + 1) * m := by ring
                  omega
                · intro n hn1 hn2
                  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
                  have hj_lt : n < m := by omega
                  have hcongr := congrFun hEq ⟨n, hj_lt⟩
                  simpa only [wFn] using hcongr
              have hdrop_eq : ((List.ofFn x).drop (i.1 * m)).drop m =
                  (List.ofFn x).drop ((i.1 + 1) * m) := by
                rw [List.drop_drop]
                congr 1
                ring
              have htail : w ++ (List.ofFn x).drop ((i.1 + 1) * m) =
                  (List.ofFn x).drop (i.1 * m) := by
                have htd := List.take_append_drop m ((List.ofFn x).drop (i.1 * m))
                rwa [hmid, hdrop_eq] at htd
              rw [List.append_assoc, htail, List.take_append_drop]⟩,
           fun t ↦ x ⟨q * m + t.1, by omega⟩)
      have hinj : Function.Injective f := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        apply Subtype.ext
        funext idx
        by_cases hlt : idx.1 < q * m
        · let i : Fin q := ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let j : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm_pos⟩
          have h1 := congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst heq) i)) j
          dsimp only [f] at h1
          have hidx : (⟨i.1 * m + j.1, by
              have hle : (i.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m i.2
              have hadd_lt : i.1 * m + j.1 < (i.1 + 1) * m := by
                rw [Nat.add_mul, one_mul]
                omega
              omega⟩ : Fin k) = idx := by
            ext
            simp only [i, j]
            exact Nat.div_add_mod' idx.1 m
          simpa only [hidx] using h1
        · push Not at hlt
          let t : Fin r := ⟨idx.1 - q * m, by omega⟩
          have h2 := congrFun (congrArg Prod.snd heq) t
          dsimp only [f] at h2
          have hidx : (⟨q * m + t.1, by omega⟩ : Fin k) = idx := by
            ext
            simp only [t]
            omega
          simpa only [hidx] using h2
      have hcard_le : (Finset.univ.filter fun x : Fin k → α ↦
          List.ofFn x ∈ ((⊤ : Language α) * {w} * ⊤)ᶜ).card ≤ Fintype.card T := by
        have hsub_card := Fintype.card_le_of_injective f hinj
        rwa [Fintype.card_subtype] at hsub_card
      have hT_card : (Fintype.card T : ℝ) =
          (((Fintype.card α : ℝ) ^ m - 1) ^ q) * ((Fintype.card α : ℝ) ^ r) := by
        have hsub_ne : Fintype.card {b : Fin m → α // b ≠ wFn} = Fintype.card α ^ m - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
            Fintype.card_fin]
        have hpos_m : 1 ≤ Fintype.card α ^ m := Nat.one_le_pow m _ Fintype.card_pos
        simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hsub_ne]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hpos_m, Nat.cast_pow,
          Nat.cast_one]
      have hpos_m : (0 : ℝ) < (Fintype.card α : ℝ) ^ m := by positivity
      have hpos_r : (0 : ℝ) < (Fintype.card α : ℝ) ^ r := by positivity
      have hpos_k : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := by positivity
      calc
        ((Finset.univ.filter fun x : Fin k → α ↦
            List.ofFn x ∈ ((⊤ : Language α) * {w} * ⊤)ᶜ).card : ℝ) /
            ((Fintype.card α : ℝ) ^ k)
            ≤ (Fintype.card T : ℝ) / ((Fintype.card α : ℝ) ^ k) := by
              gcongr
        _ = ((((Fintype.card α : ℝ) ^ m - 1) ^ q) * ((Fintype.card α : ℝ) ^ r)) /
            ((((Fintype.card α : ℝ) ^ m) ^ q) * ((Fintype.card α : ℝ) ^ r)) := by
              rw [hT_card, ← pow_mul, Nat.mul_comm, ← pow_add, hqr]
        _ = (((Fintype.card α : ℝ) ^ m - 1) / ((Fintype.card α : ℝ) ^ m)) ^ q := by
              rw [mul_div_mul_right _ _ hpos_r.ne', div_pow]
        _ = (1 - ((Fintype.card α : ℝ) ^ m)⁻¹) ^ q := by
              rw [sub_div, div_self hpos_m.ne', one_div]
    have hr_nonneg : 0 ≤ 1 - ((Fintype.card α : ℝ) ^ m)⁻¹ := by
      have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) ^ m :=
        one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := α))
      have hinv : ((Fintype.card α : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    have hr_lt : 1 - ((Fintype.card α : ℝ) ^ m)⁻¹ < 1 := by
      have hpos : (0 : ℝ) < ((Fintype.card α : ℝ) ^ m)⁻¹ := by positivity
      linarith
    have hdiv_top : Tendsto (fun k : ℕ ↦ k / m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b * m, fun k hk ↦ (Nat.le_div_iff_mul_le hm_pos).mpr hk⟩
    have hpow_zero : Tendsto (fun k : ℕ ↦ (1 - ((Fintype.card α : ℝ) ^ m)⁻¹) ^ (k / m))
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).comp hdiv_top
    have hcompl_zero : Tendsto (lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ)) atTop (𝓝 0) :=
      squeeze_zero (lengthFreq_nonneg _) hbound hpow_zero
    have hsub : Tendsto (fun k ↦ 1 - lengthFreq (((⊤ : Language α) * {w} * ⊤)ᶜ) k)
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hcompl_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [lengthFreq_compl]
    ring

/-- **Example 2.2 (`ex:density`, part 2 — Infinite Monkey Theorem)**: `δ_A(A* w A*) = 1`. -/
theorem hasDensity_factor_one {α : Type} [Fintype α] [Nonempty α] (w : List α) :
    HasDensity ((⊤ : Language α) * {w} * ⊤) 1 := by
  rw [hasDensity_iff, densityAvg_fun_eq]
  exact (tendsto_lengthFreq_factor_one w).cesaro

/-! ### 3. Lemma 2.4 (`lem:groupdensity`), Lemma 2.5 (`lem:zero`), and Remark 2.6 (`rem:kernel`) -/

/-- **Lemma 2.4 (`lem:groupdensity`)**: for a surjective morphism `η : A* →* G` onto a finite
group `G`, every fiber `η⁻¹(g)` has density `|G|⁻¹`. -/
theorem hasDensity_group_fiber {α : Type} [Fintype α] [Nonempty α]
    {G : Type*} [Group G] [Fintype G]
    (η : FreeMonoid α →* G) (hsurj : Function.Surjective η) (g : G) :
    HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' {g}) ((Fintype.card G : ℝ)⁻¹) := by
  classical
  let L : G → Language α := fun h ↦ (η ∘ FreeMonoid.ofList) ⁻¹' {h}
  have hreg : ∀ h : G, (L h).IsRegular :=
    fun h ↦ Language.IsRegular.of_finite_monoid η {h}
  let d : G → ℝ := fun h ↦ Classical.choose (exists_density_of_isRegular (hreg h))
  have hd : ∀ h : G, HasDensity (L h) (d h) :=
    fun h ↦ Classical.choose_spec (exists_density_of_isRegular (hreg h))
  have hfreq_step : ∀ (h : G) (k : ℕ),
      lengthFreq (L h) (k + 1) =
        ((Fintype.card α : ℝ)⁻¹) * ∑ a : α, lengthFreq (L ((η (FreeMonoid.of a))⁻¹ * h)) k := by
    intro h k
    rw [lengthFreq_eq]
    simp_rw [lengthFreq_eq, ← Finset.sum_div, inv_mul_eq_div, div_div, ← pow_succ]
    congr 1
    have hcard :
        (Finset.univ.filter fun w : Fin (k + 1) → α ↦ List.ofFn w ∈ L h).card =
        ∑ a : α, (Finset.univ.filter fun w : Fin k → α ↦
          List.ofFn w ∈ L ((η (FreeMonoid.of a))⁻¹ * h)).card := by
      have hbi :
          (Finset.univ.filter fun w : Fin (k + 1) → α ↦ List.ofFn w ∈ L h).card =
          (Finset.univ.filter fun p : α × (Fin k → α) ↦
            List.ofFn p.2 ∈ L ((η (FreeMonoid.of p.1))⁻¹ * h)).card := by
        refine Finset.card_bij (fun w _ ↦ (w 0, fun i ↦ w i.succ)) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hw' : η (FreeMonoid.ofList (List.ofFn w)) = h := hw
          rw [List.ofFn_succ] at hw'
          have hcons : FreeMonoid.ofList (w 0 :: List.ofFn fun i : Fin k ↦ w i.succ) =
              FreeMonoid.of (w 0) * FreeMonoid.ofList (List.ofFn fun i : Fin k ↦ w i.succ) := rfl
          rw [hcons, map_mul] at hw'
          exact eq_inv_mul_of_mul_eq hw'
        · intro w₁ _ w₂ _ heq
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact (Prod.mk.inj heq).1
          · exact congrFun (Prod.mk.inj heq).2 j
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hp' : η (FreeMonoid.ofList (List.ofFn p.2)) = (η (FreeMonoid.of p.1))⁻¹ * h := hp
          refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change η (FreeMonoid.ofList (List.ofFn (Fin.cons p.1 p.2))) = h
            rw [List.ofFn_succ, Fin.cons_zero]
            have hcons : FreeMonoid.ofList (p.1 :: List.ofFn fun i : Fin k ↦
                (Fin.cons p.1 p.2 : Fin (k + 1) → α) i.succ) =
                FreeMonoid.of p.1 * FreeMonoid.ofList (List.ofFn p.2) := by
              simp [FreeMonoid.ofList_cons]
            rw [hcons, map_mul, hp', mul_inv_cancel_left]
          · ext <;> simp
      rw [hbi]
      have hprod :
          (Finset.univ.filter fun p : α × (Fin k → α) ↦
            List.ofFn p.2 ∈ L ((η (FreeMonoid.of p.1))⁻¹ * h)) =
          Finset.univ.biUnion fun a : α ↦
            (Finset.univ.filter fun w : Fin k → α ↦
              List.ofFn w ∈ L ((η (FreeMonoid.of a))⁻¹ * h)).map
              ⟨fun w ↦ (a, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨a, w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun hmem ↦ ⟨a, w, hmem, rfl⟩,
          fun ⟨_, _, hmem, heq⟩ ↦ (Prod.mk.inj heq).1 ▸ (Prod.mk.inj heq).2 ▸ hmem⟩
      rw [hprod, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_map]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rcases hp1 with ⟨w₁, _, rfl⟩
        rcases hp2 with ⟨w₂, _, hmk⟩
        exact hne (Prod.mk.inj hmk).1.symm
    exact_mod_cast hcard
  have hharm : ∀ h : G,
      d h = ((Fintype.card α : ℝ)⁻¹) * ∑ a : α, d ((η (FreeMonoid.of a))⁻¹ * h) := by
    intro h
    have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq (L h) (k + 1))
        atTop (𝓝 (d h)) := by
      have hdiff : ∀ᶠ n : ℕ in atTop,
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq (L h) (k + 1) - densityAvg (L h) n =
          (n : ℝ)⁻¹ * (lengthFreq (L h) n - lengthFreq (L h) 0) := by
        filter_upwards [eventually_ge_atTop 1] with n _
        rw [densityAvg_eq, ← mul_sub]
        congr 1
        have hs1 := Finset.sum_range_succ (lengthFreq (L h)) n
        have hs2 := Finset.sum_range_succ' (lengthFreq (L h)) n
        linarith
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (lengthFreq (L h) n - lengthFreq (L h) 0))
          atTop (𝓝 0) := by
        have hle : ∀ n : ℕ, ‖(n : ℝ)⁻¹ * (lengthFreq (L h) n - lengthFreq (L h) 0)‖ ≤
            (1 : ℝ) / (n : ℝ) := by
          intro n
          rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n), one_div]
          have h1 : |lengthFreq (L h) n - lengthFreq (L h) 0| ≤ 1 := by
            rw [abs_le]
            have := lengthFreq_nonneg (L h) n
            have := lengthFreq_le_one (L h) n
            have := lengthFreq_nonneg (L h) 0
            have := lengthFreq_le_one (L h) 0
            constructor <;> linarith
          calc
            (n : ℝ)⁻¹ * |lengthFreq (L h) n - lengthFreq (L h) 0| ≤ (n : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg n))
            _ = (n : ℝ)⁻¹ := mul_one _
        exact squeeze_zero_norm hle (tendsto_const_div_atTop_nhds_zero_nat 1)
      have hadd := h0.add (hasDensity_iff.mp (hd h))
      rw [zero_add] at hadd
      exact hadd.congr' (hdiff.mono fun n hn ↦ by linarith)
    have hrhs : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq (L h) (k + 1))
        atTop (𝓝 (((Fintype.card α : ℝ)⁻¹) * ∑ a : α, d ((η (FreeMonoid.of a))⁻¹ * h))) := by
      have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lengthFreq (L h) (k + 1)) =
          fun n : ℕ ↦ ((Fintype.card α : ℝ)⁻¹) *
            ∑ a : α, densityAvg (L ((η (FreeMonoid.of a))⁻¹ * h)) n := by
        ext n
        simp_rw [hfreq_step, ← Finset.mul_sum, Finset.sum_comm (s := Finset.range n),
          densityAvg_eq, ← Finset.mul_sum]
        ring
      rw [heq]
      have hsum_tend : ∀ s : Finset α,
          Tendsto (fun n : ℕ ↦ ∑ a ∈ s, densityAvg (L ((η (FreeMonoid.of a))⁻¹ * h)) n)
            atTop (𝓝 (∑ a ∈ s, d ((η (FreeMonoid.of a))⁻¹ * h))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa only [Finset.sum_empty] using tendsto_const_nhds
        | @insert a t hat ih =>
          simp only [Finset.sum_insert hat]
          exact (hasDensity_iff.mp (hd ((η (FreeMonoid.of a))⁻¹ * h))).add ih
      exact (hsum_tend Finset.univ).const_mul _
    exact tendsto_nhds_unique hshift hrhs
  obtain ⟨g₀, _, hg₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset G) d Finset.univ_nonempty
  have hstep_max : ∀ h : G, d h = d g₀ → ∀ a : α, d ((η (FreeMonoid.of a))⁻¹ * h) = d g₀ := by
    intro h hh a
    by_contra hne
    have hlt : d ((η (FreeMonoid.of a))⁻¹ * h) < d g₀ :=
      lt_of_le_of_ne (hg₀_max _ (Finset.mem_univ _)) hne
    have hsum_lt : ∑ b : α, d ((η (FreeMonoid.of b))⁻¹ * h) < ∑ _b : α, d g₀ :=
      Finset.sum_lt_sum (fun b _ ↦ hg₀_max _ (Finset.mem_univ _)) ⟨a, Finset.mem_univ a, hlt⟩
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := by positivity
    have havg_lt : ((Fintype.card α : ℝ)⁻¹) * ∑ b : α, d ((η (FreeMonoid.of b))⁻¹ * h) < d g₀ := by
      calc
        ((Fintype.card α : ℝ)⁻¹) * ∑ b : α, d ((η (FreeMonoid.of b))⁻¹ * h)
            < ((Fintype.card α : ℝ)⁻¹) * ∑ _b : α, d g₀ :=
              mul_lt_mul_of_pos_left hsum_lt hpos
        _ = ((Fintype.card α : ℝ)⁻¹) * ((Fintype.card α : ℝ) * d g₀) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = d g₀ := by
              rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    rw [← hharm h, hh] at havg_lt
    exact lt_irrefl _ havg_lt
  have hword_max : ∀ w : List α, d ((η (FreeMonoid.ofList w))⁻¹ * g₀) = d g₀ := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton t a ih =>
      rw [FreeMonoid.ofList_append, map_mul, mul_inv_rev, mul_assoc]
      exact hstep_max _ ih a
  have hconst : ∀ h : G, d h = d g₀ := by
    intro h
    obtain ⟨w, hw⟩ := hsurj (g₀ * h⁻¹)
    have hcalc : (η (FreeMonoid.ofList w.toList))⁻¹ * g₀ = h := by
      change (η w)⁻¹ * g₀ = h
      rw [hw, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [← hcalc]
    exact hword_max w.toList
  have hpart : (⨆ h ∈ (Finset.univ : Finset G), L h) = (⊤ : Language α) := by
    ext w
    simp only [Language.mem_iSup, Finset.mem_univ, exists_const, mem_top_lang, iff_true]
    exact ⟨η (FreeMonoid.ofList w), rfl⟩
  have hdisj : ((Finset.univ : Finset G) : Set G).PairwiseDisjoint L := by
    intro h₁ _ h₂ _ hne
    change Disjoint (L h₁) (L h₂)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact hne (Eq.trans hw1.symm hw2)
  have hsum_dens : HasDensity (⊤ : Language α) (∑ h : G, d h) := by
    rw [← hpart]
    exact HasDensity.biSup_disjoint Finset.univ hdisj (fun h _ ↦ hd h)
  have hsum_eq_one : ∑ h : G, d h = 1 := hsum_dens.unique hasDensity_top
  have hdg₀ : d g₀ = (Fintype.card G : ℝ)⁻¹ := by
    have hsum_c : ∑ h : G, d h = (Fintype.card G : ℝ) * d g₀ := by
      simp [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_c] at hsum_eq_one
    exact (eq_inv_of_mul_eq_one_right hsum_eq_one)
  rw [← hdg₀, ← hconst g]
  exact hd g

/-- Density of a preimage `η⁻¹(S)` under a surjective morphism onto a finite group
is `|S| / |G|`. -/
theorem hasDensity_group_preimage {α : Type} [Fintype α] [Nonempty α]
    {G : Type*} [Group G] [Fintype G]
    (η : FreeMonoid α →* G) (hsurj : Function.Surjective η) (S : Set G) :
    HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' S)
      ((Nat.card S : ℝ) * (Fintype.card G : ℝ)⁻¹) := by
  classical
  let Sf : Finset G := S.toFinset
  let L : G → Language α := fun g ↦ (η ∘ FreeMonoid.ofList) ⁻¹' {g}
  have hcard : Nat.card S = Sf.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hdecomp : ((η ∘ FreeMonoid.ofList) ⁻¹' S : Language α) = ⨆ g ∈ Sf, L g := by
    apply Language.ext
    intro w
    simp only [Language.mem_iSup]
    exact ⟨fun hw ↦ ⟨η (FreeMonoid.ofList w), Set.mem_toFinset.mpr hw, rfl⟩,
      fun ⟨g, hg, hwg⟩ ↦ by
        have hwg' : η (FreeMonoid.ofList w) = g := hwg
        change η (FreeMonoid.ofList w) ∈ S
        rw [hwg']
        exact Set.mem_toFinset.mp hg⟩
  have hdisj : (Sf : Set G).PairwiseDisjoint L := by
    intro g₁ _ g₂ _ hne
    change Disjoint (L g₁) (L g₂)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact hne (Eq.trans hw1.symm hw2)
  rw [hdecomp, hcard]
  have hsum := HasDensity.biSup_disjoint Sf hdisj
    (fun g _ ↦ hasDensity_group_fiber η hsurj g)
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsum

/-- A word `w` is a *forbidden word* of a language `L` if `L ∩ A* w A* = ∅` (Section 2.1). -/
def IsForbiddenWord {α : Type} (L : Language α) (w : List α) : Prop :=
  L ⊓ ((⊤ : Language α) * {w} * ⊤) = 0

/-- Characterization of `IsForbiddenWord`. -/
theorem isForbiddenWord_iff {α : Type} {L : Language α} {w : List α} :
    IsForbiddenWord L w ↔ L ⊓ ((⊤ : Language α) * {w} * ⊤) = 0 :=
  Iff.rfl

/-- **Lemma 2.5 (`lem:zero`)**: a regular language has density `0` if and only if it has a
forbidden word (Tsuboi–Takeuchi proof via Myhill–Nerode). -/
theorem isNull_iff_exists_forbiddenWord {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hL : L.IsRegular) :
    IsNull L ↔ ∃ w : List α, IsForbiddenWord L w := by
  classical
  rw [isNull_iff]
  constructor
  · intro hnull
    by_contra hno
    push Not at hno
    have hcover : ∀ x : List α, ∃ u v : List α, x ∈ twoSidedQuotient L u v := by
      intro x
      have hne : L ⊓ ((⊤ : Language α) * {x} * ⊤) ≠ 0 := hno x
      have hne' : ∃ y : List α, y ∈ L ⊓ ((⊤ : Language α) * {x} * ⊤) := by
        by_contra hempty
        push Not at hempty
        apply hne
        ext y
        simp only [Language.notMem_zero, iff_false]
        exact hempty y
      obtain ⟨y, hy⟩ := hne'
      rw [mem_inf_lang] at hy
      obtain ⟨hyL, hyF⟩ := hy
      rw [mem_factorLang] at hyF
      obtain ⟨u, v, rfl⟩ := hyF
      exact ⟨u, v, mem_twoSidedQuotient.mpr hyL⟩
    have hfin_synt : Finite L.SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL
    let _ : Fintype L.SyntacticMonoid := Fintype.ofFinite L.SyntacticMonoid
    let rep : L.SyntacticMonoid → List α :=
      fun m ↦ (Classical.choose (homSyntacticMonoid_surjective L m)).toList
    have hrep : ∀ m : L.SyntacticMonoid,
        L.homSyntacticMonoid (FreeMonoid.ofList (rep m)) = m :=
      fun m ↦ Classical.choose_spec (homSyntacticMonoid_surjective L m)
    have hquot_eq : ∀ u v : List α,
        twoSidedQuotient L u v =
          twoSidedQuotient L
            (rep (L.homSyntacticMonoid (FreeMonoid.ofList u)))
            (rep (L.homSyntacticMonoid (FreeMonoid.ofList v))) := by
      intro u v
      ext x
      simp only [mem_twoSidedQuotient]
      have hrec := syntacticMonoid_recognizes L
      have hmul :
          L.homSyntacticMonoid (FreeMonoid.ofList (u ++ x ++ v)) =
          L.homSyntacticMonoid (FreeMonoid.ofList
            (rep (L.homSyntacticMonoid (FreeMonoid.ofList u)) ++ x ++
              rep (L.homSyntacticMonoid (FreeMonoid.ofList v)))) := by
        simp only [FreeMonoid.ofList_append, map_mul, hrep]
      have hiff : ∀ y : List α,
          y ∈ L ↔ L.homSyntacticMonoid (FreeMonoid.ofList y) ∈
            (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L := by
        intro y
        change y ∈ L ↔ y ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
          ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L)
        rw [hrec]
        exact Iff.rfl
      rw [hiff, hiff, hmul]
    let pairs : Finset (L.SyntacticMonoid × L.SyntacticMonoid) := Finset.univ
    let qfam : L.SyntacticMonoid × L.SyntacticMonoid → Language α :=
      fun p ↦ twoSidedQuotient L (rep p.1) (rep p.2)
    have hfin_cover : (⊤ : Language α) ≤ ⨆ p ∈ pairs, qfam p := by
      intro x _
      obtain ⟨u, v, huv⟩ := hcover x
      rw [hquot_eq u v] at huv
      change x ∈ (⨆ p ∈ pairs, qfam p : Language α)
      simp only [Language.mem_iSup, pairs, Finset.mem_univ, exists_const]
      exact ⟨(L.homSyntacticMonoid (FreeMonoid.ofList u),
        L.homSyntacticMonoid (FreeMonoid.ofList v)), huv⟩
    have hquot_null : ∀ p : L.SyntacticMonoid × L.SyntacticMonoid, HasDensity (qfam p) 0 := by
      intro p
      have hreg_q : (qfam p).IsRegular := by
        change (twoSidedQuotient L (rep p.1) (rep p.2)).IsRegular
        rw [twoSidedQuotient_eq_right_left]
        have hrec_L : Recognizes L.SyntacticMonoid L :=
          recognizes_iff.mpr ⟨L.homSyntacticMonoid,
            (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L, syntacticMonoid_recognizes L⟩
        exact isRegular_of_recognizes
          (recognizes_rightQuotient (recognizes_leftQuotient hrec_L (rep p.1)) (rep p.2))
      obtain ⟨r, hr⟩ := exists_density_of_isRegular hreg_q
      have hsub : ({rep p.1} : Language α) * qfam p * {rep p.2} ≤ L := by
        intro w hw
        obtain ⟨y, hy, rfl⟩ := mem_mul_singleton_mul.mp hw
        exact mem_twoSidedQuotient.mp hy
      have hscaled := hr.mul_singleton_mul (rep p.1) (rep p.2)
      have hzero : HasDensity (({rep p.1} : Language α) * qfam p * {rep p.2}) 0 :=
        hasDensity_zero_of_subset hsub hnull
      have heq0 : r * ((Fintype.card α : ℝ) ^ ((rep p.1).length + (rep p.2).length))⁻¹ = 0 :=
        hscaled.unique hzero
      have hne : ((Fintype.card α : ℝ) ^ ((rep p.1).length + (rep p.2).length))⁻¹ ≠ 0 := by
        positivity
      have hr0 : r = 0 := (mul_eq_zero.mp heq0).resolve_right hne
      rwa [hr0] at hr
    have hunion_null : ∀ s : Finset (L.SyntacticMonoid × L.SyntacticMonoid),
        HasDensity (⨆ p ∈ s, qfam p) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (⨆ p ∈ (∅ : Finset (L.SyntacticMonoid × L.SyntacticMonoid)), qfam p) =
            (0 : Language α) := by
          ext w
          simp only [Language.mem_iSup, Finset.notMem_empty, IsEmpty.exists_iff, exists_false,
            Language.notMem_zero]
        rw [h0]
        exact hasDensity_zero
      | @insert a t hat ih =>
        have hstep : (⨆ p ∈ insert a t, qfam p) = qfam a + ⨆ p ∈ t, qfam p := by
          ext w
          simp only [Language.mem_iSup, Finset.mem_insert, Language.mem_add]
          constructor
          · rintro ⟨p, rfl | hpt, hwp⟩
            · exact Or.inl hwp
            · exact Or.inr ⟨p, hpt, hwp⟩
          · rintro (hwa | ⟨p, hpt, hwp⟩)
            · exact ⟨a, Or.inl rfl, hwa⟩
            · exact ⟨p, Or.inr hpt, hwp⟩
        rw [hstep]
        rw [hasDensity_iff] at ih ⊢
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using (hasDensity_iff.mp (hquot_null a)).add ih)
          (densityAvg_nonneg _)
          (densityAvg_add_le _ _)
    have htop0 : HasDensity (⊤ : Language α) 0 :=
      hasDensity_zero_of_subset hfin_cover (hunion_null pairs)
    have h01 : (0 : ℝ) = 1 := htop0.unique hasDensity_top
    norm_num at h01
  · rintro ⟨w, hw⟩
    have hsub : L ≤ ((⊤ : Language α) * {w} * ⊤)ᶜ := by
      intro x hxL hxF
      have hmem : x ∈ L ⊓ ((⊤ : Language α) * {w} * ⊤) := ⟨hxL, hxF⟩
      rw [hw] at hmem
      exact Language.notMem_zero x hmem
    have hcompl0 : HasDensity (((⊤ : Language α) * {w} * ⊤)ᶜ) 0 := by
      simpa only [sub_self] using (hasDensity_factor_one w).compl
    exact hasDensity_zero_of_subset hsub hcompl0

/-- **Remark 2.6 (`rem:kernel`, part 1)**: for a surjective morphism `η : A* →* M` onto a finite
monoid `M`, every fiber outside the kernel `K` of `M` is null. -/
theorem hasDensity_fiber_zero_of_notMem_kernel {α : Type} [Fintype α] [Nonempty α]
    {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) (hsurj : Function.Surjective η) {m : M} (hm : m ∉ kernel M) :
    HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' {m}) 0 := by
  have hK := isTwoSidedIdeal_iff.mp (kernel_isTwoSidedIdeal M)
  obtain ⟨k, hk⟩ := hK.1
  obtain ⟨wk, hwk⟩ := hsurj k
  let Lm : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' {m}
  have hforb : IsForbiddenWord Lm wk.toList := by
    unfold IsForbiddenWord
    apply Language.ext
    intro x
    rw [mem_inf_lang]
    simp only [Language.notMem_zero, iff_false]
    rintro ⟨hxm, hxf⟩
    rw [mem_factorLang] at hxf
    rcases hxf with ⟨p, s, rfl⟩
    have hmemK : η (FreeMonoid.ofList (p ++ wk.toList ++ s)) ∈ kernel M := by
      simp only [FreeMonoid.ofList_append, map_mul]
      change η (FreeMonoid.ofList p) * η wk * η (FreeMonoid.ofList s) ∈ kernel M
      rw [hwk]
      exact (hK.2 _ (hK.2 k hk _).1 _).2
    have hxm' : η (FreeMonoid.ofList (p ++ wk.toList ++ s)) = m := hxm
    exact hm (hxm' ▸ hmemK)
  exact isNull_iff.mp ((isNull_iff_exists_forbiddenWord
    (Language.IsRegular.of_finite_monoid η {m})).mpr ⟨wk.toList, hforb⟩)

/-- **Remark 2.6 (`rem:kernel`, part 2)**: the preimage of the kernel `K` has density `1`. -/
theorem hasDensity_kernel_preimage_one {α : Type} [Fintype α] [Nonempty α]
    {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) (hsurj : Function.Surjective η) :
    HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' kernel M) 1 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let LK : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' kernel M
  let L : M → Language α := fun m ↦ (η ∘ FreeMonoid.ofList) ⁻¹' {m}
  let S : Finset M := Finset.univ.filter (· ∉ kernel M)
  have hcompl : LKᶜ = ⨆ m ∈ S, L m := by
    apply Language.ext
    intro w
    rw [mem_compl_lang]
    simp only [Language.mem_iSup]
    exact ⟨fun hw ↦ ⟨η (FreeMonoid.ofList w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩,
      fun ⟨m, hm, hwm⟩ ↦ by
        have hwm' : η (FreeMonoid.ofList w) = m := hwm
        change η (FreeMonoid.ofList w) ∉ kernel M
        rw [hwm']
        exact (Finset.mem_filter.mp hm).2⟩
  have hdisj : (S : Set M).PairwiseDisjoint L := by
    intro m₁ _ m₂ _ hne
    change Disjoint (L m₁) (L m₂)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact hne (Eq.trans hw1.symm hw2)
  have h0 : HasDensity LKᶜ 0 := by
    rw [hcompl]
    have hsum := HasDensity.biSup_disjoint S hdisj
      (fun m hm ↦ hasDensity_fiber_zero_of_notMem_kernel η hsurj (Finset.mem_filter.mp hm).2)
    simpa only [Finset.sum_const_zero] using hsum
  have hcc : (LKᶜ)ᶜ = LK := compl_compl LK
  change HasDensity LK 1
  rw [← hcc]
  simpa only [sub_zero] using h0.compl

/-- **Remark 2.6 (`rem:kernel`, part 3)**: every fiber in the kernel `K` has strictly positive
density. -/
theorem exists_pos_density_fiber_of_mem_kernel {α : Type} [Fintype α] [Nonempty α]
    {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) (hsurj : Function.Surjective η) {m : M} (hm : m ∈ kernel M) :
    ∃ r : ℝ, 0 < r ∧ HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' {m}) r := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let L : M → Language α := fun x ↦ (η ∘ FreeMonoid.ofList) ⁻¹' {x}
  let d : M → ℝ := fun x ↦
    Classical.choose (exists_density_of_isRegular (Language.IsRegular.of_finite_monoid η {x}))
  have hd : ∀ x : M, HasDensity (L x) (d x) := fun x ↦
    Classical.choose_spec
      (exists_density_of_isRegular (Language.IsRegular.of_finite_monoid η {x}))
  let Kfin : Finset M := Finset.univ.filter (· ∈ kernel M)
  have hdecomp : ((η ∘ FreeMonoid.ofList) ⁻¹' kernel M : Language α) = ⨆ x ∈ Kfin, L x := by
    apply Language.ext
    intro w
    simp only [Language.mem_iSup]
    exact ⟨fun hw ↦ ⟨η (FreeMonoid.ofList w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩,
      fun ⟨x, hx, hwx⟩ ↦ by
        have hwx' : η (FreeMonoid.ofList w) = x := hwx
        change η (FreeMonoid.ofList w) ∈ kernel M
        rw [hwx']
        exact (Finset.mem_filter.mp hx).2⟩
  have hdisj : (Kfin : Set M).PairwiseDisjoint L := by
    intro x₁ _ x₂ _ hne
    change Disjoint (L x₁) (L x₂)
    rw [disjoint_lang_iff]
    intro w hw1 hw2
    exact hne (Eq.trans hw1.symm hw2)
  have hsum_K : HasDensity ((η ∘ FreeMonoid.ofList) ⁻¹' kernel M) (∑ x ∈ Kfin, d x) := by
    rw [hdecomp]
    exact HasDensity.biSup_disjoint Kfin hdisj (fun x _ ↦ hd x)
  have hsum1 : ∑ x ∈ Kfin, d x = 1 := hsum_K.unique (hasDensity_kernel_preimage_one η hsurj)
  have hex_pos : ∃ n ∈ Kfin, 0 < d n := by
    by_contra hno
    push Not at hno
    have hle0 : ∑ x ∈ Kfin, d x ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨n, hnK, hdn_pos⟩ := hex_pos
  have hn_mem : n ∈ kernel M := (Finset.mem_filter.mp hnK).2
  have hm_eq : m ∈ {z : M | ∃ a b : M, a * n * b = z} :=
    (kernel_eq_twoSidedPrincipal hn_mem) ▸ hm
  obtain ⟨a, b, hab⟩ := hm_eq
  obtain ⟨wa, hwa⟩ := hsurj a
  obtain ⟨wb, hwb⟩ := hsurj b
  have hsub : ({wa.toList} : Language α) * L n * {wb.toList} ≤ L m := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_mul_singleton_mul.mp hw
    have hy' : η (FreeMonoid.ofList y) = n := hy
    change η (FreeMonoid.ofList (wa.toList ++ y ++ wb.toList)) = m
    simp only [FreeMonoid.ofList_append, map_mul]
    change η wa * η (FreeMonoid.ofList y) * η wb = m
    rw [hwa, hy', hwb, hab]
  have hscaled := (hd n).mul_singleton_mul wa.toList wb.toList
  have hle : d n * ((Fintype.card α : ℝ) ^ (wa.toList.length + wb.toList.length))⁻¹ ≤ d m :=
    hscaled.mono hsub (hd m)
  have hpos_m : 0 < d m := lt_of_lt_of_le (by positivity) hle
  exact ⟨d m, hpos_m, hd m⟩


end Papers.arxiv_2506_14134
