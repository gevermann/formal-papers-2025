module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.PolishRokhlin
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.FraisseMeasure
public import Papers.arxiv_2501_17098.Ultrahomogeneous
public import Papers.arxiv_2501_17098.BalancedMatrices
public import Papers.arxiv_2501_17098.RokhlinCriteria
public import Papers.arxiv_2501_17098.CycleTuples
public import Papers.arxiv_2501_17098.CofinalAmalgamation
public import Papers.arxiv_2501_17098.RationalGoodMeasures

/-!
# Amalgamation for $\mathbb{Q}$-Like Sets and the Dichotomy for Non-$\mathbb{Q}$-Like Measures

Formalizes the second half of Section 5 (`\label{sec:amalgam-2}`, lines 890–951) of Doucha,
Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Theorem 5.10 (`\label{th:Amalg}`, `hasAmalgamation_cyclePartMatrix_of_isQLike`)**:
   when `V` is `ℚ`-like and `μ` is full and maximal with `clopenValuesSet μ = V`, the cycle
   subcategory `\mathcal{C}_V` has amalgamation.
2. **Corollary 5.11 (`\label{co:GoodAmalg}`, `hasStrongRokhlinProperty_of_isQLike`)**:
   for every good measure `μ` whose clopen values set `V` is `ℚ`-like, `Homeo(2^ℕ, μ)` has the
   strong Rokhlin property.
3. **Lemma 5.9 (`\label{lem:Q-in-V}`, `isQLike_iff_rat_subset_and_hasRokhlinProperty`)**:
   a group-like set `V = clopenValuesSet μ` (for a good measure `μ`) is `ℚ`-like if and only if
   `ℚ ∩ [0, 1] ⊆ V` and `Homeo(2^ℕ, μ)` has the Rokhlin property.
4. **Rescaled group-like sets and Proposition 5.12 (`\label{pro:dychotomy-dense}`,
   `dichotomy_rescaledValues_rokhlin`)**: for any group-like set `V` and positive `a ∈ V`,
   `rescaledValues V a = { v / a | v ∈ V } ∩ [0, 1]` is group-like; if `V` is `ℚ`-like then
   `Homeo(2^ℕ, μ_a)` has the strong Rokhlin property for all `a ∈ V \ {0}`, whereas if `V` is not
   `ℚ`-like then `Homeo(2^ℕ, μ_a)` fails the Rokhlin property for `a ∈ V` arbitrarily close to `1`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Rescaled Group-Like Sets -/

section RescaledValues

/-- The rescaled set `V_a = { v / a | v ∈ V } ∩ [0, 1]` for a positive element `a ∈ V`. -/
def rescaledValues (V : Set ℝ) (a : ℝ) : Set ℝ :=
  { x : ℝ | ∃ v ∈ V, v / a = x } ∩ Icc 0 1

/-- Definitional unfolding of `rescaledValues`. -/
theorem rescaledValues_def (V : Set ℝ) (a : ℝ) :
    rescaledValues V a = { x : ℝ | ∃ v ∈ V, v / a = x } ∩ Icc 0 1 :=
  rfl

@[simp]
theorem mem_rescaledValues_iff {V : Set ℝ} {a x : ℝ} :
    x ∈ rescaledValues V a ↔ (∃ v ∈ V, v / a = x) ∧ 0 ≤ x ∧ x ≤ 1 :=
  Iff.rfl

lemma div_mem_rescaledValues {V : Set ℝ} {a v : ℝ} (ha : 0 < a) (hv : v ∈ V)
    (hv0 : 0 ≤ v) (hva : v ≤ a) :
    v / a ∈ rescaledValues V a :=
  ⟨⟨v, hv, rfl⟩, div_nonneg hv0 ha.le, (div_le_one ha).mpr hva⟩

/-- For every group-like set `V` and positive `a ∈ V`, the rescaled set `rescaledValues V a` is
group-like. -/
theorem isGroupLike_rescaledValues {V : Set ℝ} (hV : IsGroupLike V) {a : ℝ}
    (haV : a ∈ V) (ha : 0 < a) :
    IsGroupLike (rescaledValues V a) := by
  have ha_le1 : a ≤ 1 := hV.le_one haV
  refine ⟨⟨⟨0, hV.zero_mem, zero_div a⟩, le_rfl, zero_le_one⟩,
    ⟨⟨a, haV, div_self ha.ne'⟩, zero_le_one, le_rfl⟩, inter_subset_right, ?_, ?_, ?_⟩
  · have himg : { x : ℝ | ∃ v ∈ V, v / a = x } = (fun v : ℝ ↦ v / a) '' V := rfl
    rw [rescaledValues, himg]
    exact (hV.countable.image (fun v : ℝ ↦ v / a)).mono inter_subset_left
  · have hstep : ∀ x ∈ rescaledValues V a, 0 < x →
        ∃ y ∈ rescaledValues V a, 0 < y ∧ y < x := by
      rintro x ⟨⟨v, hvV, rfl⟩, hx0, hx1⟩ hx_pos
      have hv_pos : 0 < v := (div_pos_iff_of_pos_right ha).mp hx_pos
      obtain ⟨w, hwV, hw_pos, hw_lt⟩ := hV.exists_mem_Ioo le_rfl hv_pos (hV.le_one hvV)
      refine ⟨w / a, div_mem_rescaledValues ha hwV hw_pos.le
        (hw_lt.le.trans ((div_le_one ha).mp hx1)),
        div_pos hw_pos ha, div_lt_div_of_pos_right hw_lt ha⟩
    choose next hnext_mem hnext_pos hnext_lt using hstep
    let seq : ℕ → { x : ℝ // x ∈ rescaledValues V a ∧ 0 < x } :=
      Nat.rec ⟨1, ⟨⟨a, haV, div_self ha.ne'⟩, zero_le_one, le_rfl⟩, zero_lt_one⟩
        fun _ prev ↦ ⟨next prev.1 prev.2.1 prev.2.2,
          hnext_mem prev.1 prev.2.1 prev.2.2, hnext_pos prev.1 prev.2.1 prev.2.2⟩
    have hanti : StrictAnti (fun n ↦ (seq n).1) :=
      strictAnti_nat_of_succ_lt fun n ↦ hnext_lt (seq n).1 (seq n).2.1 (seq n).2.2
    exact Set.infinite_of_injective_forall_mem hanti.injective fun n ↦ (seq n).2.1
  · obtain ⟨G, hVG⟩ := hV.2.2.2.2.2
    refine ⟨G.map (AddMonoidHom.mulRight a⁻¹), ext fun x ↦ ?_⟩
    simp only [mem_rescaledValues_iff, mem_inter_iff, mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, hvV, rfl⟩, hx0, hx1⟩
      rw [hVG] at hvV
      exact ⟨⟨hx0, hx1⟩, v, hvV.2, (div_eq_mul_inv v a).symm⟩
    · rintro ⟨⟨hx0, hx1⟩, g, hgG, rfl⟩
      have hg_div : g / a = g * a⁻¹ := div_eq_mul_inv g a
      have hg0 : 0 ≤ g := (div_nonneg_iff.mp (hg_div.symm ▸ hx0)).resolve_right
        (fun h ↦ not_lt_of_ge h.2 ha) |>.1
      have hga_le : g ≤ a := (div_le_one ha).mp (hg_div.symm ▸ hx1)
      have hgV : g ∈ V := by rw [hVG]; exact ⟨⟨hg0, hga_le.trans ha_le1⟩, hgG⟩
      exact ⟨⟨g, hgV, hg_div⟩, hx0, hx1⟩

/-- For every `ℚ`-like set `V` and positive `a ∈ V`, the rescaled set `rescaledValues V a` is
`ℚ`-like. -/
theorem isQLike_rescaledValues {V : Set ℝ} (hV : IsQLike V) {a : ℝ}
    (haV : a ∈ V) (ha : 0 < a) :
    IsQLike (rescaledValues V a) := by
  refine ⟨isGroupLike_rescaledValues hV.1 haV ha, ?_⟩
  obtain ⟨_, W, hVW⟩ := hV
  have ha_le1 : a ≤ 1 := (hVW ▸ haV).1.2
  refine ⟨W.map (LinearMap.mulLeft ℚ a⁻¹), ext fun x ↦ ?_⟩
  simp only [mem_rescaledValues_iff, mem_inter_iff, mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨v, hvV, rfl⟩, hx0, hx1⟩
    rw [hVW] at hvV
    exact ⟨⟨hx0, hx1⟩, v, hvV.2,
      by dsimp only [LinearMap.mulLeft_apply]; rw [mul_comm, ← div_eq_mul_inv]⟩
  · rintro ⟨⟨hx0, hx1⟩, w, hwW, rfl⟩
    have hw_div : w / a = a⁻¹ * w := by rw [div_eq_mul_inv, mul_comm]
    have hw0 : 0 ≤ w := (div_nonneg_iff.mp (hw_div.symm ▸ hx0)).resolve_right
      (fun h ↦ not_lt_of_ge h.2 ha) |>.1
    have hwa_le : w ≤ a := (div_le_one ha).mp (hw_div.symm ▸ hx1)
    have hwV : w ∈ V := by rw [hVW]; exact ⟨⟨hw0, hwa_le.trans ha_le1⟩, hwW⟩
    exact ⟨⟨w, hwV, hw_div⟩, hx0, hx1⟩

/-- If `V` is group-like but not `ℚ`-like, there exist `b ∈ V ∩ (0, 1)` and `n > 1` with
`b / n ∉ V`. -/
private lemma exists_not_div_nat_mem_of_not_isQLike {V : Set ℝ} (hV : IsGroupLike V)
    (hnotQ : ¬ IsQLike V) :
    ∃ b ∈ V, 0 < b ∧ b < 1 ∧ ∃ n : ℕ, 1 < n ∧ b / (n : ℝ) ∉ V := by
  by_contra hall
  push Not at hall
  have hdiv_all : ∀ v ∈ V, ∀ n : ℕ, 0 < n → v / (n : ℝ) ∈ V := by
    intro v hvV n hn
    rcases eq_or_lt_of_le (hV.nonneg hvV) with rfl | hv_pos
    · simpa using hV.zero_mem
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn_gt1
      · simpa using hvV
      · rcases eq_or_lt_of_le (hV.le_one hvV) with rfl | hv_lt1
        · obtain ⟨b, hbV, hb_pos, hb_lt1⟩ := hV.exists_mem_Ioo le_rfl zero_lt_one le_rfl
          have h1 : b / (n : ℝ) ∈ V := hall b hbV hb_pos hb_lt1 n hn_gt1
          have h2 : (1 - b) / (n : ℝ) ∈ V :=
            hall (1 - b) (hV.one_sub_mem hbV) (sub_pos.mpr hb_lt1) (by linarith) n hn_gt1
          have hsum_eq : b / (n : ℝ) + (1 - b) / (n : ℝ) = 1 / (n : ℝ) := by
            rw [← add_div, add_sub_cancel]
          have hsum_le : b / (n : ℝ) + (1 - b) / (n : ℝ) ≤ 1 := by
            rw [hsum_eq, div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hn
          rw [← hsum_eq]; exact hV.add_mem_of_le_one h1 h2 hsum_le
        · exact hall v hvV hv_pos hv_lt1 n hn_gt1
  obtain ⟨G, hVG⟩ := hV.2.2.2.2.2
  have h1G : (1 : ℝ) ∈ G := (hVG ▸ hV.one_mem).2
  let W : Submodule ℚ ℝ :=
    { carrier := { x : ℝ | ∃ m : ℕ, 0 < m ∧ (m : ℝ) * x ∈ G }
      add_mem' := by
        rintro x y ⟨m₁, hm₁, hx⟩ ⟨m₂, hm₂, hy⟩
        refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, ?_⟩
        have heq : ((m₁ * m₂ : ℕ) : ℝ) * (x + y) =
            ((m₂ : ℕ) • ((m₁ : ℝ) * x)) + ((m₁ : ℕ) • ((m₂ : ℝ) * y)) := by
          simp only [Nat.cast_mul, nsmul_eq_mul]; ring
        rw [heq]; exact G.add_mem (G.nsmul_mem hx m₂) (G.nsmul_mem hy m₁)
      zero_mem' := ⟨1, zero_lt_one, by simp⟩
      smul_mem' := by
        rintro q x ⟨m, hm, hx⟩
        refine ⟨m * q.den, Nat.mul_pos hm q.pos, ?_⟩
        have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
        have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        have heq : ((m * q.den : ℕ) : ℝ) * (q • x) = q.num • ((m : ℝ) * x) := by
          rw [Rat.smul_def, hq, zsmul_eq_mul, Nat.cast_mul]; field_simp [hden_ne]
        rw [heq]; exact G.zsmul_mem hx q.num }
  apply hnotQ
  refine ⟨hV, W, ext fun x ↦ ?_⟩
  simp only [mem_inter_iff, mem_Icc]
  refine ⟨fun hxV ↦ ?_, fun ⟨⟨hx0, hx1⟩, m, hm, hmxG⟩ ↦ ?_⟩
  · have hxG := hVG ▸ hxV; exact ⟨hxG.1, 1, zero_lt_one, by simpa using hxG.2⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let k : ℕ := ⌊(m : ℝ) * x⌋₊
    let r : ℝ := (m : ℝ) * x - (k : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hm_pos.le hx0))
    have hr1 : r ≤ 1 := by
      have hlt : (m : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _; dsimp only [r]; linarith
    have hkG : (k : ℝ) ∈ G := by
      have : (k : ℝ) = k • (1 : ℝ) := by simp [nsmul_eq_mul]
      rw [this]; exact G.nsmul_mem h1G k
    have hrV : r ∈ V := by rw [hVG]; exact ⟨⟨hr0, hr1⟩, G.sub_mem hmxG hkG⟩
    have h1_div : (1 : ℝ) / (m : ℝ) ∈ V := hdiv_all 1 hV.one_mem m hm
    have hx_eq : x = (k : ℝ) * ((1 : ℝ) / (m : ℝ)) + r / (m : ℝ) := by
      dsimp only [r]; field_simp [hm_pos.ne']; ring
    have hkx_le : (k : ℝ) * ((1 : ℝ) / (m : ℝ)) ≤ 1 := by
      have hk_le : (k : ℝ) ≤ (m : ℝ) * x := Nat.floor_le (mul_nonneg hm_pos.le hx0)
      have hmx_le : (m : ℝ) * x ≤ (m : ℝ) := mul_le_of_le_one_right hm_pos.le hx1
      calc
        (k : ℝ) * ((1 : ℝ) / (m : ℝ)) = (k : ℝ) / (m : ℝ) := by ring
        _ ≤ (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (hk_le.trans hmx_le) hm_pos.le
        _ = 1 := div_self hm_pos.ne'
    rw [hx_eq]
    exact hV.add_mem_of_le_one (hV.nsmul_mem_of_le_one h1_div hkx_le) (hdiv_all r hrV m hm)
      (hx_eq ▸ hx1)

end RescaledValues

/-! ### 2. Cycle Decomposition and Amalgamation in $\mathcal{C}_V$ (Theorem 5.10) -/

section CycleAmalgamation

private lemma add_sub_mod_add_mod_eq {n s v : ℕ} (hn : 0 < n) (hv : v < n) :
    (v + (n - s % n) + s) % n = v := by
  have h1 : s % n ≤ s := Nat.mod_le s n
  have h2 : s % n ≤ n := (Nat.mod_lt s hn).le
  have hq := Nat.mod_add_div s n
  have heq : v + (n - s % n) + s = v + n + n * (s / n) := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private lemma clopenPartition_cell_meas_pos {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (P : ClopenPartition) (p : P.cells) :
    0 < ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  have hne0 := hfull.open_pos _ p.1.isClopen.isOpen (P.nonempty_cells p.1 p.2)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))

private lemma exists_pos_pow_eq_of_finite {α : Type*} [Finite α] (e : α ≃ α) (x : α) :
    ∃ k : ℕ, 0 < k ∧ (e ^ k) x = x := by
  have hnot_inj : ¬ Function.Injective (fun n : ℕ ↦ (e ^ n) x) :=
    not_injective_infinite_finite _
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨a, b, heq, hne⟩ := hnot_inj
  wlog hlt : a < b generalizing a b
  · exact this b a heq.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
  apply (e ^ a).injective
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]

private def sameOrbitSetoid {α : Type*} [Finite α] (e : α ≃ α) : Setoid α where
  r x y := ∃ t : ℕ, (e ^ t) x = y
  iseqv :=
    { refl := fun x ↦ ⟨0, rfl⟩
      symm := by
        rintro x y ⟨t, rfl⟩
        obtain ⟨k, hk, hxk⟩ := exists_pos_pow_eq_of_finite e x
        have hmk : ∀ m : ℕ, (e ^ (m * k)) x = x := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hxk, ih]
        have hle : t ≤ (t + 1) * k := by have : 1 ≤ k := hk; nlinarith
        refine ⟨(t + 1) * k - t, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hmk (t + 1)]
      trans := by
        rintro x y z ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
        exact ⟨t₂ + t₁, by rw [pow_add, Equiv.Perm.mul_apply]⟩ }

private structure CycleDecompData {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) where
  ι : Type
  fintype : Fintype ι
  decEq : DecidableEq ι
  nonempty : Nonempty ι
  len : ι → ℕ
  len_pos : ∀ c, 0 < len c
  wt : ι → ℝ
  wt_mem : ∀ c, wt c ∈ V
  wt_pos : ∀ c, 0 < wt c
  cellEquiv : (Σ c : ι, Fin (len c)) ≃ A.P.cells
  mat_eq : ∀ x y : A.P.cells,
    A.mat x y =
      let _ := Classical.propDecidable
      if h : ∃ (c : ι) (t : Fin (len c)),
          x = cellEquiv ⟨c, t⟩ ∧
            y = cellEquiv ⟨c, ⟨(t.1 + 1) % len c, Nat.mod_lt _ (len_pos c)⟩⟩
      then wt h.choose else 0
  meas_eq : ∀ (c : ι) (t : Fin (len c)),
    ((μ ((cellEquiv ⟨c, t⟩).1 : Set CantorSpace) : ℝ≥0) : ℝ) = wt c

private lemma CycleDecompData.cellEquiv_congr {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {A : BalancedPartMatrix V μ} (d : CycleDecompData A)
    {c₁ c₂ : d.ι} (hc : c₁ = c₂) (t₁ : Fin (d.len c₁)) (t₂ : Fin (d.len c₂))
    (ht : t₁.1 = t₂.1) : d.cellEquiv ⟨c₁, t₁⟩ = d.cellEquiv ⟨c₂, t₂⟩ := by
  subst hc; congr 2; exact Fin.ext ht

private noncomputable def cycleDecompOfIsCyclePartMatrix {V : Set ℝ}
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    {A : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A) :
    CycleDecompData A := by
  classical
  let σ : A.P.cells → A.P.cells := fun p ↦ (hA p).choose
  have hσ_pos : ∀ p : A.P.cells, 0 < A.mat p (σ p) := fun p ↦ (hA p).choose_spec.1
  have hσ_zero : ∀ p p' : A.P.cells, p' ≠ σ p → A.mat p p' = 0 := fun p p' hne ↦ by
    by_contra hne0
    exact hne ((hA p).unique (lt_of_le_of_ne (A.isBalanced.1.1 p p') (Ne.symm hne0))
      (hA p).choose_spec.1)
  have hσ_val : ∀ p : A.P.cells, A.mat p (σ p) = ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) :=
    fun p ↦ by
      rw [← A.compatible p, Finset.sum_eq_single (σ p)]
      · intro p' _ hne; exact hσ_zero p p' hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hσ_surj : Function.Surjective σ := fun p' ↦ by
    have hpos := clopenPartition_cell_meas_pos hfull A.P p'
    rw [← A.compatible p'] at hpos
    have hcol : 0 < ∑ p : A.P.cells, A.mat p p' := by
      have hb := A.isBalanced.1.2 p'; simp only [Matrix.of_apply] at hb; linarith
    have hex : ∃ p : A.P.cells, 0 < A.mat p p' := by
      by_contra hall; push Not at hall
      have : ∑ p : A.P.cells, A.mat p p' = 0 :=
        Finset.sum_eq_zero fun p _ ↦ le_antisymm (hall p) (A.isBalanced.1.1 p p')
      linarith
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, ((hA p).unique hp (hA p).choose_spec.1).symm⟩
  let eσ : A.P.cells ≃ A.P.cells :=
    Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp hσ_surj)
  have hσ_inv : ∀ p : A.P.cells, A.mat (eσ p) (eσ (eσ p)) = A.mat p (eσ p) := fun p ↦ by
    have h1 := A.isBalanced.1.2 (eσ p); simp only [Matrix.of_apply] at h1
    rw [Finset.sum_eq_single (eσ (eσ p)), Finset.sum_eq_single p] at h1
    · exact h1
    · intro q _ hne; exact hσ_zero q (eσ p) fun h ↦ hne (eσ.injective h.symm)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro q _ hne; exact hσ_zero (eσ p) q hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hσ_pow_inv : ∀ (t : ℕ) (p : A.P.cells),
      A.mat ((eσ ^ t) p) (eσ ((eσ ^ t) p)) = A.mat p (eσ p) := by
    intro t p; induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ_inv, ih]
  let S := sameOrbitSetoid eσ
  let ι := Quotient S
  have hne_cells : Nonempty A.P.cells := by
    obtain ⟨p, -⟩ := A.P.existsUnique_mem (fun _ ↦ false); exact ⟨p⟩
  let base (c : ι) : A.P.cells := Quotient.out c
  have hbase_mk (c : ι) : (⟦base c⟧ : ι) = c := Quotient.out_eq c
  let per (c : ι) : ℕ := Nat.find (exists_pos_pow_eq_of_finite eσ (base c))
  have hper_pos (c : ι) : 0 < per c :=
    (Nat.find_spec (exists_pos_pow_eq_of_finite eσ (base c))).1
  have hper_eq (c : ι) : (eσ ^ (per c)) (base c) = base c :=
    (Nat.find_spec (exists_pos_pow_eq_of_finite eσ (base c))).2
  have hper_min (c : ι) {d : ℕ} (hd0 : 0 < d) (hdl : d < per c) :
      (eσ ^ d) (base c) ≠ base c :=
    fun h ↦ Nat.find_min (exists_pos_pow_eq_of_finite eσ (base c)) hdl ⟨hd0, h⟩
  have hpow_mod (c : ι) (t : ℕ) : (eσ ^ t) (base c) = (eσ ^ (t % per c)) (base c) := by
    have hmul : ∀ q : ℕ, (eσ ^ (per c * q)) (base c) = base c := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hper_eq]
    conv_lhs => rw [← Nat.mod_add_div t (per c), pow_add, Equiv.Perm.mul_apply, hmul (t / per c)]
  let toCell (a : Σ c : ι, Fin (per c)) : A.P.cells := (eσ ^ a.2.1) (base a.1)
  have htoCell_mk (a : Σ c : ι, Fin (per c)) : (⟦toCell a⟧ : ι) = a.1 :=
    (Quotient.sound (s := S) (a := base a.1) (b := toCell a) ⟨a.2.1, rfl⟩).symm.trans
      (hbase_mk a.1)
  have htoCell_bij : Function.Bijective toCell := by
    refine ⟨fun a₁ a₂ heq ↦ ?_, fun p ↦ ?_⟩
    · have hc : a₁.1 = a₂.1 := (htoCell_mk a₁).symm.trans ((congrArg (Quotient.mk S) heq).trans
        (htoCell_mk a₂))
      rcases a₁ with ⟨c₁, t₁⟩; rcases a₂ with ⟨c₂, t₂⟩; dsimp only at hc; subst hc
      congr 1; ext; by_contra hne
      rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq' | hgt
      · apply hper_min c₁ (Nat.sub_pos_of_lt hlt) (by omega)
        apply (eσ ^ t₁.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq.symm
      · exact hne heq'
      · apply hper_min c₁ (Nat.sub_pos_of_lt hgt) (by omega)
        apply (eσ ^ t₂.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact heq
    · obtain ⟨t, ht⟩ := Quotient.exact (hbase_mk (⟦p⟧ : ι))
      refine ⟨⟨⟦p⟧, ⟨t % per ⟦p⟧, Nat.mod_lt t (hper_pos _)⟩⟩, ?_⟩
      dsimp only [toCell]; rw [← hpow_mod, ht]
  let cellEquiv : (Σ c : ι, Fin (per c)) ≃ A.P.cells := Equiv.ofBijective toCell htoCell_bij
  have hstep (c : ι) (t : Fin (per c)) :
      eσ (cellEquiv ⟨c, t⟩) =
        cellEquiv ⟨c, ⟨(t.1 + 1) % per c, Nat.mod_lt _ (hper_pos c)⟩⟩ := by
    change eσ ((eσ ^ t.1) (base c)) = (eσ ^ ((t.1 + 1) % per c)) (base c)
    rw [← hpow_mod c (t.1 + 1), pow_succ', Equiv.Perm.mul_apply]
  refine
    { ι := ι, fintype := inferInstance, decEq := inferInstance,
      nonempty := ⟨⟦hne_cells.some⟧⟩, len := per, len_pos := hper_pos,
      wt := fun c ↦ A.mat (base c) (eσ (base c)),
      wt_mem := fun c ↦ A.mem_V _ _, wt_pos := fun c ↦ hσ_pos (base c),
      cellEquiv := cellEquiv,
      mat_eq := fun x y ↦ by
        obtain ⟨⟨c, t⟩, rfl⟩ := cellEquiv.surjective x
        have hstep_ct := hstep c t
        split_ifs with hex
        · generalize hex.choose = c', hex.choose_spec = hspec
          obtain ⟨t', h1, h2⟩ := hspec
          have hpair := cellEquiv.injective h1
          have hc_eq : c = c' := congrArg Sigma.fst hpair
          subst hc_eq
          have ht_eq : t = t' := eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
          subst ht_eq; rw [h2, ← hstep_ct]; exact hσ_pow_inv t.1 (base c)
        · exact hσ_zero _ _ fun hy ↦ hex ⟨c, t, rfl, hy.trans hstep_ct⟩
      meas_eq := fun c t ↦ by rw [← hσ_val, ← hσ_pow_inv t.1 (base c)]; rfl }

private lemma cycleMor_comm_step {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B) (hA : IsCyclePartMatrix A)
    (p : B ⟶ A) (b : B.P.cells) :
    p.toFun (hB b).choose = (hA (p.toFun b)).choose := by
  classical
  have hb_pos : 0 < B.mat b (hB b).choose := (hB b).choose_spec.1
  have ha_eq := p.isBalancedMor.2 (p.toFun b) (p.toFun (hB b).choose)
  simp only [Matrix.of_apply] at ha_eq
  have ha_pos : 0 < A.mat (p.toFun b) (p.toFun (hB b).choose) := by
    rw [ha_eq]
    let f (q q' : B.P.cells) : ℝ :=
      if p.toFun q = p.toFun b ∧ p.toFun q' = p.toFun (hB b).choose
      then B.mat q q' else 0
    have hf_nonneg : ∀ q q', 0 ≤ f q q' := fun q q' ↦ by
      dsimp only [f]; split_ifs
      · exact B.isBalanced.1.1 q q'
      · exact le_rfl
    have hterm : f b (hB b).choose = B.mat b (hB b).choose := by dsimp only [f]; simp
    have hle1 : f b (hB b).choose ≤ ∑ q' : B.P.cells, f b q' :=
      Finset.single_le_sum (f := f b) (fun q' _ ↦ hf_nonneg b q') (Finset.mem_univ (hB b).choose)
    have hle2 : ∑ q' : B.P.cells, f b q' ≤ ∑ q : B.P.cells, ∑ q' : B.P.cells, f q q' :=
      Finset.single_le_sum (f := fun q ↦ ∑ q', f q q')
        (fun q _ ↦ Finset.sum_nonneg fun q' _ ↦ hf_nonneg q q') (Finset.mem_univ b)
    have hle12 : f b (hB b).choose ≤ ∑ q : B.P.cells, ∑ q' : B.P.cells, f q q' :=
      hle1.trans hle2
    exact lt_of_lt_of_le (hterm ▸ hb_pos) (by convert hle12)
  exact (hA (p.toFun b)).unique ha_pos (hA (p.toFun b)).choose_spec.1

/-- **Theorem 5.10 (`\label{th:Amalg}`)**: When `V` is `ℚ`-like and `μ` is full and maximal with
`clopenValuesSet μ = V`, the subcategory `\mathcal{C}_V` of cycle partition matrices has
amalgamation. -/
theorem hasAmalgamation_cyclePartMatrix_of_isQLike {V : Set ℝ} (hV : IsQLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) :
    HasAmalgamation
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) := by
  classical
  rintro ⟨A, hA⟩ ⟨B₀, hB₀⟩ ⟨B₁, hB₁⟩ ⟨p₀⟩ ⟨p₁⟩
  let dA := cycleDecompOfIsCyclePartMatrix hfull hA
  let d₀ := cycleDecompOfIsCyclePartMatrix hfull hB₀
  let d₁ := cycleDecompOfIsCyclePartMatrix hfull hB₁
  let _ := dA.fintype; let _ := dA.decEq; let _ := dA.nonempty
  let _ := d₀.fintype; let _ := d₀.decEq; let _ := d₀.nonempty
  let _ := d₁.fintype; let _ := d₁.decEq; let _ := d₁.nonempty
  -- Helper analyzing any cycle morphism `p : B ⟶ A` on `dB` and `dA`
  have analyzeMor : ∀ {B : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B)
      (dB : CycleDecompData B) [Fintype dB.ι] [DecidableEq dB.ι] (p : B ⟶ A),
      ∃ (π : dB.ι → dA.ι) (w : dB.ι → ℕ) (off : dB.ι → ℕ),
        (∀ cB, 0 < w cB) ∧
        (∀ cB, dB.len cB = w cB * dA.len (π cB)) ∧
        (∀ (cB : dB.ι) (u : Fin (dB.len cB)),
          p.toFun (dB.cellEquiv ⟨cB, u⟩) =
            dA.cellEquiv ⟨π cB, ⟨(u.1 + off cB) % dA.len (π cB),
              Nat.mod_lt _ (dA.len_pos (π cB))⟩⟩) ∧
        (∀ cA : dA.ι,
          dA.wt cA =
            ∑ cB ∈ Finset.univ.filter (fun cB : dB.ι ↦ π cB = cA),
              (w cB : ℝ) * dB.wt cB) := by
    intro B hB dB _ _ p
    let _ := dB.nonempty
    let b0 (cB : dB.ι) : B.P.cells := dB.cellEquiv ⟨cB, ⟨0, dB.len_pos cB⟩⟩
    let a0 (cB : dB.ι) := dA.cellEquiv.symm (p.toFun (b0 cB))
    let π (cB : dB.ι) : dA.ι := (a0 cB).1
    let off (cB : dB.ι) : ℕ := (a0 cB).2.1
    have hstepB : ∀ (cB : dB.ι) (u : Fin (dB.len cB)),
        (hB (dB.cellEquiv ⟨cB, u⟩)).choose =
          dB.cellEquiv ⟨cB, ⟨(u.1 + 1) % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩⟩ := by
      intro cB u
      have hpos : 0 < B.mat (dB.cellEquiv ⟨cB, u⟩)
          (dB.cellEquiv ⟨cB, ⟨(u.1 + 1) % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩⟩) := by
        rw [dB.mat_eq]; split_ifs with hex
        · exact dB.wt_pos _
        · exact absurd ⟨cB, u, rfl, rfl⟩ hex
      exact ((hB _).unique hpos (hB _).choose_spec.1).symm
    have hstepA : ∀ (cA : dA.ι) (t : Fin (dA.len cA)),
        (hA (dA.cellEquiv ⟨cA, t⟩)).choose =
          dA.cellEquiv ⟨cA, ⟨(t.1 + 1) % dA.len cA, Nat.mod_lt _ (dA.len_pos cA)⟩⟩ := by
      intro cA t
      have hpos : 0 < A.mat (dA.cellEquiv ⟨cA, t⟩)
          (dA.cellEquiv ⟨cA, ⟨(t.1 + 1) % dA.len cA, Nat.mod_lt _ (dA.len_pos cA)⟩⟩) := by
        rw [dA.mat_eq]; split_ifs with hex
        · exact dA.wt_pos _
        · exact absurd ⟨cA, t, rfl, rfl⟩ hex
      exact ((hA _).unique hpos (hA _).choose_spec.1).symm
    have hp_val : ∀ (cB : dB.ι) (k : ℕ),
        p.toFun (dB.cellEquiv ⟨cB, ⟨k % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩⟩) =
          dA.cellEquiv ⟨π cB, ⟨(k + off cB) % dA.len (π cB),
            Nat.mod_lt _ (dA.len_pos (π cB))⟩⟩ := by
      intro cB k; induction k with
      | zero =>
        have hz : (⟨0 % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩ : Fin (dB.len cB)) =
            ⟨0, dB.len_pos cB⟩ := Fin.ext (Nat.zero_mod _)
        rw [hz]
        have ha : (⟨(0 + off cB) % dA.len (π cB), Nat.mod_lt _ (dA.len_pos (π cB))⟩ :
            Fin (dA.len (π cB))) = (a0 cB).2 := by
          ext; dsimp only [off]; rw [zero_add, Nat.mod_eq_of_lt (a0 cB).2.2]
        rw [ha]; exact (dA.cellEquiv.apply_symm_apply _).symm
      | succ k ih =>
        have h1 : (⟨(k + 1) % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩ : Fin (dB.len cB)) =
            ⟨((k % dB.len cB) + 1) % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩ :=
          Fin.ext (by simp [Nat.add_mod])
        rw [h1, ← hstepB cB ⟨k % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩,
          cycleMor_comm_step hB hA p, ih, hstepA]
        congr 2; refine Fin.ext ?_; dsimp only
        rw [Nat.mod_add_mod, add_right_comm]
    have hdvd : ∀ cB : dB.ι, dA.len (π cB) ∣ dB.len cB := by
      intro cB
      have h0 := hp_val cB 0
      have hL := hp_val cB (dB.len cB)
      simp only [Nat.mod_self, Nat.zero_mod, zero_add] at h0 hL
      have heq := dA.cellEquiv.injective (h0.symm.trans hL)
      have hv : (dB.len cB + off cB) % dA.len (π cB) = off cB % dA.len (π cB) :=
        (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm
      set n := dA.len (π cB); set L := dB.len cB
      have hn : 0 < n := dA.len_pos (π cB)
      have hmod1 : (L % n + off cB % n) % n = off cB % n := by rwa [Nat.add_mod] at hv
      have hL0 : L % n = 0 := by
        have h1 : L % n < n := Nat.mod_lt _ hn
        have h2 : off cB % n < n := Nat.mod_lt _ hn
        by_contra hne0
        rcases lt_trichotomy (L % n + off cB % n) n with hlt | heq' | hgt
        · rw [Nat.mod_eq_of_lt hlt] at hmod1; omega
        · rw [heq', Nat.mod_self] at hmod1; omega
        · rw [Nat.mod_eq_sub_mod hgt.le, Nat.mod_eq_of_lt (by omega)] at hmod1; omega
      exact Nat.dvd_of_mod_eq_zero hL0
    let w (cB : dB.ι) : ℕ := dB.len cB / dA.len (π cB)
    have hw_mul : ∀ cB : dB.ι, dB.len cB = w cB * dA.len (π cB) := fun cB ↦
      (Nat.div_mul_cancel (hdvd cB)).symm
    have hw_pos : ∀ cB : dB.ι, 0 < w cB := fun cB ↦ by
      have hlen := dB.len_pos cB; rw [hw_mul cB] at hlen; exact Nat.pos_of_mul_pos_right hlen
    have hp_fin : ∀ (cB : dB.ι) (u : Fin (dB.len cB)),
        p.toFun (dB.cellEquiv ⟨cB, u⟩) =
          dA.cellEquiv ⟨π cB, ⟨(u.1 + off cB) % dA.len (π cB),
            Nat.mod_lt _ (dA.len_pos (π cB))⟩⟩ := fun cB u ↦ by
      have h := hp_val cB u.1
      have hu : (⟨u.1 % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩ : Fin (dB.len cB)) = u :=
        Fin.ext (Nat.mod_eq_of_lt u.2)
      rwa [hu] at h
    refine ⟨π, w, off, hw_pos, hw_mul, hp_fin, fun cA ↦ ?_⟩
    let t0 : Fin (dA.len cA) := ⟨0, dA.len_pos cA⟩
    have hfib := p.sum_fiber_eq (dA.cellEquiv ⟨cA, t0⟩)
    rw [dA.meas_eq cA t0] at hfib
    rw [hfib, ← dB.cellEquiv.sum_comp, Fintype.sum_sigma]
    have hsum_split : (∑ cB : dB.ι, ∑ u : Fin (dB.len cB),
        let _ := Classical.propDecidable
        if p.toFun (dB.cellEquiv ⟨cB, u⟩) = dA.cellEquiv ⟨cA, t0⟩
        then ((μ ((dB.cellEquiv ⟨cB, u⟩).1 : Set CantorSpace) : ℝ≥0) : ℝ) else 0) =
        ∑ cB ∈ Finset.univ.filter (fun cB : dB.ι ↦ π cB = cA),
          (w cB : ℝ) * dB.wt cB := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun cB _ ↦ ?_
      by_cases hc : π cB = cA
      · simp only [hc, ↓reduceIte]; subst hc
        let eFin : Fin (w cB) × Fin (dA.len (π cB)) ≃ Fin (dB.len cB) :=
          finProdFinEquiv.trans (Fin.castOrderIso (hw_mul cB).symm).toEquiv
        rw [← eFin.sum_comp]; simp_rw [dB.meas_eq cB]
        have hefin_val : ∀ (r : Fin (w cB)) (t : Fin (dA.len (π cB))),
            (eFin (r, t)).1 = t.1 + dA.len (π cB) * r.1 := fun _ _ ↦ rfl
        have hcond_iff : ∀ (r : Fin (w cB)) (t : Fin (dA.len (π cB))),
            (p.toFun (dB.cellEquiv ⟨cB, eFin (r, t)⟩) = dA.cellEquiv ⟨π cB, t0⟩) ↔
              (t.1 + off cB) % dA.len (π cB) = 0 := by
          intro r t; rw [hp_fin cB (eFin (r, t))]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp
              (dA.cellEquiv.injective h)).2)
            rw [hefin_val] at hv
            have hmod : (t.1 + dA.len (π cB) * r.1 + off cB) % dA.len (π cB) =
                (t.1 + off cB) % dA.len (π cB) := by
              have : t.1 + dA.len (π cB) * r.1 + off cB =
                  (t.1 + off cB) + dA.len (π cB) * r.1 := by ring
              rw [this, Nat.add_mul_mod_self_left]
            dsimp only at hv; rwa [hmod] at hv
          · congr 2; refine Fin.ext ?_; dsimp only; rw [hefin_val]
            have : t.1 + dA.len (π cB) * r.1 + off cB =
                (t.1 + off cB) + dA.len (π cB) * r.1 := by ring
            rw [this, Nat.add_mul_mod_self_left]; exact h
        let n := dA.len (π cB); let o := off cB; have hn : 0 < n := dA.len_pos (π cB)
        let tStar : Fin n := ⟨(n - o % n) % n, Nat.mod_lt _ hn⟩
        have htStar_mod : ∀ t : Fin n, (t.1 + o) % n = 0 ↔ t = tStar := by
          intro t
          have h1 : (t.1 + o) % n = (t.1 + o % n) % n := (Nat.add_mod_mod t.1 o n).symm
          refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ ?_⟩
          · rw [h1] at h; have ht_lt : t.1 < n := t.2; have ho_lt : o % n < n := Nat.mod_lt _ hn
            rcases eq_or_ne (o % n) 0 with h0 | hne0
            · rw [h0, add_zero, Nat.mod_eq_of_lt ht_lt] at h; simp [tStar, h0, h]
            · rcases lt_trichotomy (t.1 + o % n) n with hlt | heq' | hgt
              · rw [Nat.mod_eq_of_lt hlt] at h; omega
              · dsimp only [tStar]; have hsub : n - o % n = t.1 := by omega
                rw [hsub, Nat.mod_eq_of_lt ht_lt]
              · rw [Nat.mod_eq_sub_mod hgt.le, Nat.mod_eq_of_lt (by omega)] at h; omega
          · subst h; dsimp only [tStar]
            rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.mod_lt _ hn).le,
              Nat.mod_self]
        have hinner_sum : ∀ r : Fin (w cB),
            (∑ t : Fin n,
              if p.toFun (dB.cellEquiv ⟨cB, eFin (r, t)⟩) = dA.cellEquiv ⟨π cB, t0⟩
              then dB.wt cB else 0) = dB.wt cB := by
          intro r
          rw [Finset.sum_eq_single tStar]
          · simp [(hcond_iff r tStar).mpr ((htStar_mod tStar).mpr rfl)]
          · intro t _ hne
            have hfalse : p.toFun (dB.cellEquiv ⟨cB, eFin (r, t)⟩) ≠ dA.cellEquiv ⟨π cB, t0⟩ :=
              fun h ↦ hne ((htStar_mod t).mp ((hcond_iff r t).mp h))
            simp [hfalse]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Fintype.sum_prod_type]
        calc
          (∑ x : Fin (w cB), ∑ y : Fin n,
              if p.toFun (dB.cellEquiv ⟨cB, eFin (x, y)⟩) = dA.cellEquiv ⟨π cB, t0⟩
              then dB.wt cB else 0)
            = ∑ x : Fin (w cB), dB.wt cB := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              convert hinner_sum r
          _ = (w cB : ℝ) * dB.wt cB := by simp [Finset.sum_const, nsmul_eq_mul]
      · simp only [hc, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ ↦ ?_; rw [hp_fin cB u]
        have hne : dA.cellEquiv ⟨π cB, ⟨(u.1 + off cB) % dA.len (π cB),
            Nat.mod_lt _ (dA.len_pos (π cB))⟩⟩ ≠ dA.cellEquiv ⟨cA, t0⟩ :=
          fun h ↦ hc (congrArg Sigma.fst (dA.cellEquiv.injective h))
        simp [hne]
    exact hsum_split
  obtain ⟨π₀, w₀, off₀, hw₀_pos, hw₀_mul, hp₀_fin, hwt₀_sum⟩ :=
    @analyzeMor _ hB₀ d₀ d₀.fintype d₀.decEq p₀
  obtain ⟨π₁, w₁, off₁, hw₁_pos, hw₁_mul, hp₁_fin, hwt₁_sum⟩ :=
    @analyzeMor _ hB₁ d₁ d₁.fintype d₁.decEq p₁
  -- For each cycle `cA` of `A`, apply Lemma 2.1 to the strand weights over `cA`
  let Fib₀ (cA : dA.ι) := Σ c₀ : { c₀ : d₀.ι // π₀ c₀ = cA }, Fin (w₀ c₀.1)
  let Fib₁ (cA : dA.ι) := Σ c₁ : { c₁ : d₁.ι // π₁ c₁ = cA }, Fin (w₁ c₁.1)
  have hFib₀_pos : ∀ cA : dA.ι, 0 < Fintype.card (Fib₀ cA) := fun cA ↦ by
    obtain ⟨b, hb⟩ := p₀.isBalancedMor.1 (dA.cellEquiv ⟨cA, ⟨0, dA.len_pos cA⟩⟩)
    obtain ⟨⟨c₀, u⟩, rfl⟩ := d₀.cellEquiv.surjective b; rw [hp₀_fin] at hb
    exact Fintype.card_pos_iff.mpr
      ⟨⟨⟨c₀, congrArg Sigma.fst (dA.cellEquiv.injective hb)⟩, ⟨0, hw₀_pos c₀⟩⟩⟩
  have hFib₁_pos : ∀ cA : dA.ι, 0 < Fintype.card (Fib₁ cA) := fun cA ↦ by
    obtain ⟨b, hb⟩ := p₁.isBalancedMor.1 (dA.cellEquiv ⟨cA, ⟨0, dA.len_pos cA⟩⟩)
    obtain ⟨⟨c₁, u⟩, rfl⟩ := d₁.cellEquiv.surjective b; rw [hp₁_fin] at hb
    exact Fintype.card_pos_iff.mpr
      ⟨⟨⟨c₁, congrArg Sigma.fst (dA.cellEquiv.injective hb)⟩, ⟨0, hw₁_pos c₁⟩⟩⟩
  let eFib₀ (cA : dA.ι) : Fin (Fintype.card (Fib₀ cA)) ≃ Fib₀ cA :=
    (Fintype.equivFin (Fib₀ cA)).symm
  let eFib₁ (cA : dA.ι) : Fin (Fintype.card (Fib₁ cA)) ≃ Fib₁ cA :=
    (Fintype.equivFin (Fib₁ cA)).symm
  have hcommon : ∀ cA : dA.ι,
      ∃ (m : ℕ) (_ : 0 < m) (z : Fin m → ℝ)
        (g₀ : Fin m → Fib₀ cA) (g₁ : Fin m → Fib₁ cA),
        (∀ s, z s ∈ V ∧ 0 < z s) ∧
        (∀ idx : Fib₀ cA, d₀.wt idx.1.1 =
          ∑ s ∈ Finset.univ.filter (fun s ↦ g₀ s = idx), z s) ∧
        (∀ idx : Fib₁ cA, d₁.wt idx.1.1 =
          ∑ s ∈ Finset.univ.filter (fun s ↦ g₁ s = idx), z s) := by
    intro cA
    obtain ⟨m, hm, z, f₀, f₁, hz, hf₀, hf₁⟩ :=
      hV.1.exists_common_partition (hFib₀_pos cA) (hFib₁_pos cA)
        (fun i ↦ d₀.wt (eFib₀ cA i).1.1) (fun i ↦ ⟨d₀.wt_mem _, d₀.wt_pos _⟩)
        (fun j ↦ d₁.wt (eFib₁ cA j).1.1) (fun j ↦ ⟨d₁.wt_mem _, d₁.wt_pos _⟩)
        (by
          have hs0 : (∑ i, d₀.wt (eFib₀ cA i).1.1) = dA.wt cA := by
            rw [(eFib₀ cA).sum_comp (fun x : Fib₀ cA ↦ d₀.wt x.1.1), Fintype.sum_sigma]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.sum_subtype (Finset.univ.filter (fun c₀ : d₀.ι ↦ π₀ c₀ = cA))
              (fun c₀ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
              (fun c₀ ↦ (w₀ c₀ : ℝ) * d₀.wt c₀)]
            exact (hwt₀_sum cA).symm
          have hs1 : (∑ j, d₁.wt (eFib₁ cA j).1.1) = dA.wt cA := by
            rw [(eFib₁ cA).sum_comp (fun x : Fib₁ cA ↦ d₁.wt x.1.1), Fintype.sum_sigma]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.sum_subtype (Finset.univ.filter (fun c₁ : d₁.ι ↦ π₁ c₁ = cA))
              (fun c₁ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
              (fun c₁ ↦ (w₁ c₁ : ℝ) * d₁.wt c₁)]
            exact (hwt₁_sum cA).symm
          rw [hs0, hs1])
    refine ⟨m, hm, z, fun s ↦ eFib₀ cA (f₀ s), fun s ↦ eFib₁ cA (f₁ s), hz, ?_, ?_⟩
    · intro idx
      have h1 := hf₀ ((eFib₀ cA).symm idx); rw [(eFib₀ cA).apply_symm_apply] at h1
      exact h1.trans (Finset.sum_congr (by ext s; simp [Equiv.eq_symm_apply]) fun _ _ ↦ rfl)
    · intro idx
      have h1 := hf₁ ((eFib₁ cA).symm idx); rw [(eFib₁ cA).apply_symm_apply] at h1
      exact h1.trans (Finset.sum_congr (by ext s; simp [Equiv.eq_symm_apply]) fun _ _ ↦ rfl)
  choose m hm_pos z_sub g₀ g₁ hz_prop hg₀_sum hg₁_sum using hcommon
  -- Assemble the amalgam `C` consisting of cycles `(cA, s)` of length `w₀ * w₁ * n_cA`
  let CycC := Σ cA : dA.ι, Fin (m cA)
  let c0Of (cs : CycC) : d₀.ι := (g₀ cs.1 cs.2).1.1
  let c1Of (cs : CycC) : d₁.ι := (g₁ cs.1 cs.2).1.1
  have hc0_proj (cs : CycC) : π₀ (c0Of cs) = cs.1 := (g₀ cs.1 cs.2).1.2
  have hc1_proj (cs : CycC) : π₁ (c1Of cs) = cs.1 := (g₁ cs.1 cs.2).1.2
  let multC (cs : CycC) : ℕ := w₀ (c0Of cs) * w₁ (c1Of cs)
  have hmultC_pos (cs : CycC) : 0 < multC cs := Nat.mul_pos (hw₀_pos _) (hw₁_pos _)
  let lenC (cs : CycC) : ℕ := multC cs * dA.len cs.1
  have hlenC_pos (cs : CycC) : 0 < lenC cs := Nat.mul_pos (hmultC_pos cs) (dA.len_pos cs.1)
  let wtC (cs : CycC) : ℝ := z_sub cs.1 cs.2 / (multC cs : ℝ)
  have hwtC_mem (cs : CycC) : wtC cs ∈ V :=
    hV.div_nat_mem (hz_prop cs.1 cs.2).1 (hmultC_pos cs)
  have hwtC_pos (cs : CycC) : 0 < wtC cs :=
    div_pos (hz_prop cs.1 cs.2).2 (Nat.cast_pos.mpr (hmultC_pos cs))
  let EdgeC := Σ cs : CycC, Fin (lenC cs)
  have hEdgeC_ne : Nonempty EdgeC :=
    ⟨⟨⟨dA.nonempty.some, ⟨0, hm_pos _⟩⟩, ⟨0, hlenC_pos _⟩⟩⟩
  have hsum_EdgeC : (∑ e : EdgeC, wtC e.1) = 1 := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm : ∀ cs : CycC, (lenC cs : ℝ) * wtC cs = (dA.len cs.1 : ℝ) * z_sub cs.1 cs.2 := by
      intro cs; dsimp only [lenC, wtC]; rw [Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (hmultC_pos cs).ne']
    simp_rw [hterm]
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum]
    have hz_sumA : ∀ cA : dA.ι, (∑ s : Fin (m cA), z_sub cA s) = dA.wt cA := by
      intro cA
      have hs0 : (∑ idx : Fib₀ cA, d₀.wt idx.1.1) = dA.wt cA := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.sum_subtype (Finset.univ.filter (fun c₀ : d₀.ι ↦ π₀ c₀ = cA))
          (fun c₀ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
          (fun c₀ ↦ (w₀ c₀ : ℝ) * d₀.wt c₀)]
        exact (hwt₀_sum cA).symm
      rw [← hs0]
      have hpart : (∑ idx : Fib₀ cA, ∑ s ∈ Finset.univ.filter (fun s ↦ g₀ cA s = idx),
          z_sub cA s) = ∑ s : Fin (m cA), z_sub cA s := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single (g₀ cA s)]
        · simp
        · intro idx _ hne; simp [Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [← hpart]; refine Finset.sum_congr rfl fun idx _ ↦ (hg₀_sum cA idx).symm
    simp_rw [hz_sumA]
    have h1 := A.isBalanced.2; simp only [Matrix.of_apply] at h1
    rw [← h1, ← dA.cellEquiv.sum_comp]
    have hrowA : ∀ x : A.P.cells, (∑ y : A.P.cells, A.mat x y) =
        ((μ (x.1 : Set CantorSpace) : ℝ≥0) : ℝ) := A.compatible
    simp_rw [hrowA, Fintype.sum_sigma, dA.meas_eq]
    simp [Finset.sum_const, nsmul_eq_mul]
  let eEdgeC : Fin (Fintype.card EdgeC) ≃ EdgeC := (Fintype.equivFin EdgeC).symm
  obtain ⟨PC, ePC, hePC⟩ := hmax.1 (Fintype.card EdgeC) (fun i ↦ wtC (eEdgeC i).1)
    (Fintype.card_pos_iff.mpr hEdgeC_ne)
    (fun i ↦ ⟨hVμ.symm ▸ hwtC_mem (eEdgeC i).1, hwtC_pos (eEdgeC i).1⟩)
    (by rw [eEdgeC.sum_comp (fun e : EdgeC ↦ wtC e.1), hsum_EdgeC])
  let eC : EdgeC ≃ PC.cells := eEdgeC.symm.trans ePC
  have heC_meas : ∀ e : EdgeC, ((μ ((eC e).1 : Set CantorSpace) : ℝ≥0) : ℝ) = wtC e.1 := fun e ↦ by
    simpa [eC] using hePC (eEdgeC.symm e)
  let nextEdgeC (e : EdgeC) : EdgeC :=
    ⟨e.1, ⟨(e.2.1 + 1) % lenC e.1, Nat.mod_lt _ (hlenC_pos e.1)⟩⟩
  let prevEdgeC (e : EdgeC) : EdgeC :=
    ⟨e.1, ⟨(e.2.1 + (lenC e.1 - 1)) % lenC e.1, Nat.mod_lt _ (hlenC_pos e.1)⟩⟩
  let eStepC : EdgeC ≃ EdgeC :=
    { toFun := nextEdgeC, invFun := prevEdgeC
      left_inv := fun ⟨cs, u⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext (by
        dsimp only [nextEdgeC, prevEdgeC]
        rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' (hlenC_pos cs),
          Nat.add_mod_right, Nat.mod_eq_of_lt u.2])))
      right_inv := fun ⟨cs, u⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext (by
        dsimp only [nextEdgeC, prevEdgeC]
        rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (hlenC_pos cs),
          Nat.add_mod_right, Nat.mod_eq_of_lt u.2]))) }
  let σC : PC.cells ≃ PC.cells := eC.symm.trans (eStepC.trans eC)
  have hσC_fst : ∀ y : PC.cells, (eC.symm (σC y)).1 = (eC.symm y).1 := fun y ↦ by
    simp [σC, eStepC, nextEdgeC]
  let C : BalancedPartMatrix V μ :=
    { P := PC
      mat := fun y y' ↦ if y' = σC y then wtC (eC.symm y).1 else 0
      mem_V := fun y y' ↦ by
        split_ifs
        · exact hwtC_mem _
        · exact hV.1.zero_mem
      isBalanced := by
        refine ⟨⟨fun y y' ↦ ?_, fun y ↦ ?_⟩, ?_⟩
        · simp only [Matrix.of_apply]
          split_ifs
          · exact (hwtC_pos _).le
          · exact le_rfl
        · simp only [Matrix.of_apply]
          rw [Finset.sum_eq_single (σC y), Finset.sum_eq_single (σC.symm y)]
          · simp only [↓reduceIte, σC.apply_symm_apply]
            have h1 := hσC_fst (σC.symm y); rw [σC.apply_symm_apply] at h1; rw [h1]
          · intro y' _ hne; have : y ≠ σC y' := fun h ↦ hne (σC.injective (by simp [← h]))
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro y' _ hne; simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [Matrix.of_apply]
          have hrow : ∀ y : PC.cells,
              (∑ y' : PC.cells, if y' = σC y then wtC (eC.symm y).1 else 0) =
                wtC (eC.symm y).1 := fun y ↦ by
            rw [Finset.sum_eq_single (σC y)]; · simp
            · intro y' _ hne; simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp_rw [hrow]; rw [eC.symm.sum_comp (fun e : EdgeC ↦ wtC e.1), hsum_EdgeC]
      compatible := fun y ↦ by
        rw [Finset.sum_eq_single (σC y)]
        · simp only [↓reduceIte]; exact (heC_meas (eC.symm y)).symm.trans (by simp)
        · intro y' _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem }
  have hC_cyc : IsCyclePartMatrix C := fun y ↦
    ⟨σC y, by simp [C, hwtC_pos], fun y' hy' ↦ by by_contra hne; simp [C, hne] at hy'⟩
  -- Symmetric projection morphism verification for both `B₀` and `B₁`
  have mkProjMor : ∀ {B : BalancedPartMatrix V μ} (dB : CycleDecompData B)
      (π : dB.ι → dA.ι) (w : dB.ι → ℕ) (hw_pos : ∀ cB, 0 < w cB)
      (cOf : CycC → dB.ι) (hc_proj : ∀ cs, π (cOf cs) = cs.1)
      (wOther : CycC → ℕ) (hwOther_pos : ∀ cs, 0 < wOther cs)
      (hlenC_eq : ∀ cs, lenC cs = wOther cs * dB.len (cOf cs))
      (hwtC_eq : ∀ cs, (wOther cs : ℝ) * wtC cs = z_sub cs.1 cs.2 / (w (cOf cs) : ℝ))
      (hfib_sum : ∀ cB : dB.ι,
        (∑ s ∈ Finset.univ.filter (fun s : Fin (m (π cB)) ↦ cOf ⟨π cB, s⟩ = cB),
          z_sub (π cB) s) = (w cB : ℝ) * dB.wt cB)
      (shift : CycC → ℕ),
      IsBalancedMor (Matrix.of C.mat) (Matrix.of B.mat)
        (fun y : PC.cells ↦
          let e := eC.symm y
          dB.cellEquiv ⟨cOf e.1,
            ⟨(e.2.1 + shift e.1) % dB.len (cOf e.1), Nat.mod_lt _ (dB.len_pos _)⟩⟩) := by
    intro B dB π w hw_pos cOf hc_proj wOther hwOther_pos hlenC_eq hwtC_eq hfib_sum shift
    let _ := dB.fintype; let _ := dB.decEq; let _ := dB.nonempty
    let mapB (y : PC.cells) : B.P.cells :=
      let e := eC.symm y
      dB.cellEquiv ⟨cOf e.1,
        ⟨(e.2.1 + shift e.1) % dB.len (cOf e.1), Nat.mod_lt _ (dB.len_pos _)⟩⟩
    have hdvd_len (cs : CycC) : dB.len (cOf cs) ∣ lenC cs :=
      ⟨wOther cs, by rw [hlenC_eq cs, mul_comm]⟩
    refine (isBalancedMor_iff_filter (Matrix.of C.mat) (Matrix.of B.mat) mapB).mpr
      ⟨fun b ↦ ?_, fun b b' ↦ ?_⟩
    · obtain ⟨⟨cB, v⟩, rfl⟩ := dB.cellEquiv.surjective b
      let cA := π cB
      have hne_s : ∃ s : Fin (m cA), cOf ⟨cA, s⟩ = cB := by
        by_contra hemp; push Not at hemp
        have h1 := hfib_sum cB
        rw [Finset.sum_filter] at h1
        have hzero : (∑ s : Fin (m (π cB)),
            if cOf ⟨π cB, s⟩ = cB then z_sub (π cB) s else 0) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hemp s)
        have h1' : (∑ s : Fin (m (π cB)),
            if cOf ⟨π cB, s⟩ = cB then z_sub (π cB) s else 0) = (w cB : ℝ) * dB.wt cB := by
          convert h1
        rw [hzero] at h1'
        linarith [mul_pos (Nat.cast_pos.mpr (hw_pos cB)) (dB.wt_pos cB)]
      obtain ⟨s, hcB_eq⟩ := hne_s
      let cs : CycC := ⟨cA, s⟩
      have hlen_le : dB.len cB ≤ lenC cs :=
        Nat.le_of_dvd (hlenC_pos cs) (hcB_eq ▸ hdvd_len cs)
      let u_val : ℕ := (v.1 + (dB.len cB - shift cs % dB.len cB)) % dB.len cB
      refine ⟨eC ⟨cs, ⟨u_val, lt_of_lt_of_le (Nat.mod_lt _ (dB.len_pos cB)) hlen_le⟩⟩, ?_⟩
      dsimp only [mapB]; rw [Equiv.symm_apply_apply]
      refine dB.cellEquiv_congr hcB_eq _ _ ?_
      dsimp only [u_val]; rw [hcB_eq, Nat.mod_add_mod]
      exact add_sub_mod_add_mod_eq (dB.len_pos cB) v.2
    · simp only [Matrix.of_apply]
      obtain ⟨⟨cB, v⟩, rfl⟩ := dB.cellEquiv.surjective b
      let cA := π cB
      let vNext : Fin (dB.len cB) := ⟨(v.1 + 1) % dB.len cB, Nat.mod_lt _ (dB.len_pos cB)⟩
      have hmap_step : ∀ y : PC.cells, mapB (σC y) =
          dB.cellEquiv ⟨cOf (eC.symm y).1,
            ⟨(((eC.symm y).2.1 + shift (eC.symm y).1) % dB.len (cOf (eC.symm y).1) + 1) %
              dB.len (cOf (eC.symm y).1), Nat.mod_lt _ (dB.len_pos _)⟩⟩ := fun y ↦ by
        dsimp only [mapB, σC, Equiv.trans_apply, eStepC, Equiv.coe_fn_mk, nextEdgeC]
        rw [Equiv.symm_apply_apply]; congr 2; refine Fin.ext ?_; dsimp only
        rw [Nat.add_mod _ (shift _), Nat.mod_mod_of_dvd _ (hdvd_len _), ← Nat.add_mod,
          Nat.mod_add_mod, add_right_comm]
      by_cases hb' : b' = dB.cellEquiv ⟨cB, vNext⟩
      · subst hb'; rw [dB.mat_eq]
        split_ifs with hex
        · have hch : hex.choose = cB := by
            obtain ⟨u, h1, _⟩ := hex.choose_spec
            exact (congrArg Sigma.fst (dB.cellEquiv.injective h1)).symm
          rw [hch]
          have hpair_iff : ∀ y y' : PC.cells,
            (mapB y = dB.cellEquiv ⟨cB, v⟩ ∧ mapB y' = dB.cellEquiv ⟨cB, vNext⟩ ∧
              y' = σC y) ↔
            (y' = σC y ∧ ∃ (s : Fin (m cA)) (hs : cOf ⟨cA, s⟩ = cB)
              (r' : Fin (wOther ⟨cA, s⟩)),
              eC.symm y = ⟨⟨cA, s⟩,
                ⟨r'.1 * dB.len cB +
                  (v.1 + (dB.len cB - shift ⟨cA, s⟩ % dB.len cB)) % dB.len cB, by
                  have hlen_prod : lenC ⟨cA, s⟩ = wOther ⟨cA, s⟩ * dB.len cB := by
                    rw [hlenC_eq ⟨cA, s⟩, hs]
                  rw [hlen_prod]
                  have hlt_v := Nat.mod_lt
                    (v.1 + (dB.len cB - shift ⟨cA, s⟩ % dB.len cB)) (dB.len_pos cB)
                  nlinarith [r'.2]⟩⟩) := by
            intro y y'; refine ⟨?_, ?_⟩
            · rintro ⟨hy, hy', rfl⟩; refine ⟨rfl, ?_⟩
              rcases h : eC.symm y with ⟨⟨cA', s⟩, u⟩
              have hy_inj : (⟨cOf ⟨cA', s⟩,
                  ⟨(u.1 + shift ⟨cA', s⟩) % dB.len (cOf ⟨cA', s⟩),
                    Nat.mod_lt _ (dB.len_pos _)⟩⟩ : Σ c, Fin (dB.len c)) = ⟨cB, v⟩ := by
                apply dB.cellEquiv.injective
                rw [← hy]; dsimp only [mapB]; rw [h]
              have hc_eq : cOf ⟨cA', s⟩ = cB := congrArg Sigma.fst hy_inj
              have hcA_eq : cA' = cA := (hc_proj ⟨cA', s⟩).symm.trans (congrArg π hc_eq)
              subst cA'
              refine ⟨s, hc_eq, ?_⟩
              have hu_mod : (u.1 + shift ⟨cA, s⟩) % dB.len cB = v.1 := by
                have hv_val : ∀ (c' : dB.ι) (hcc : c' = cB) (u' : Fin (dB.len c')),
                    u' ≍ v → u'.1 = v.1 := by
                  rintro _ rfl u' hu'; exact congrArg Fin.val (eq_of_heq hu')
                have h1 := hv_val _ hc_eq _ (Sigma.mk.inj_iff.mp hy_inj).2
                rw [hc_eq] at h1; exact h1
              have hq_lt : u.1 / dB.len cB < wOther ⟨cA, s⟩ := by
                have hs_len : lenC ⟨cA, s⟩ = wOther ⟨cA, s⟩ * dB.len cB := by
                  rw [hlenC_eq ⟨cA, s⟩, hc_eq]
                rw [Nat.div_lt_iff_lt_mul (dB.len_pos cB), ← hs_len]
                exact u.2
              refine ⟨⟨u.1 / dB.len cB, hq_lt⟩, ?_⟩
              congr 1; ext; dsimp only
              have hu_div := (Nat.div_add_mod u.1 (dB.len cB)).symm; rw [mul_comm] at hu_div
              suffices hrem : u.1 % dB.len cB =
                  (v.1 + (dB.len cB - shift ⟨cA, s⟩ % dB.len cB)) % dB.len cB by
                conv_lhs => rw [hu_div, hrem]
              rw [← hu_mod, ← Nat.mod_add_mod u.1 (dB.len cB), Nat.mod_add_mod, add_right_comm]
              exact (add_sub_mod_add_mod_eq (s := shift ⟨cA, s⟩) (dB.len_pos cB)
                (Nat.mod_lt u.1 (dB.len_pos cB))).symm
            · rintro ⟨rfl, s, hs, r', he⟩
              have hy_eq : y = eC _ := (eC.symm_apply_eq).mp he
              have hmap_y : mapB y = dB.cellEquiv ⟨cB, v⟩ := by
                rw [hy_eq]; dsimp only [mapB]; rw [Equiv.symm_apply_apply]
                refine dB.cellEquiv_congr hs _ _ ?_; dsimp only; rw [hs]
                rw [add_assoc (r'.1 * dB.len cB), Nat.mul_add_mod_self_right, Nat.mod_add_mod]
                exact add_sub_mod_add_mod_eq (dB.len_pos cB) v.2
              refine ⟨hmap_y, ?_, rfl⟩; rw [hmap_step y]
              have hc_fst : cOf (eC.symm y).1 = cB := by rw [he]; exact hs
              have hmod_v : ((eC.symm y).2.1 + shift (eC.symm y).1) %
                  dB.len (cOf (eC.symm y).1) = v.1 := by
                have h1 := dB.cellEquiv.injective hmap_y
                have hv_val : ∀ (c' : dB.ι) (hcc : c' = cB) (u' : Fin (dB.len c')),
                    u' ≍ v → u'.1 = v.1 := by
                  rintro _ rfl u' hu'; exact congrArg Fin.val (eq_of_heq hu')
                exact hv_val _ hc_fst _ (Sigma.mk.inj_iff.mp h1).2
              refine dB.cellEquiv_congr hc_fst _ _ ?_; dsimp only [vNext]
              conv_lhs => rw [Nat.add_mod, hmod_v, ← Nat.add_mod]
              rw [hc_fst]
          let J := Σ (s : { s : Fin (m cA) // cOf ⟨cA, s⟩ = cB }), Fin (wOther ⟨cA, s.1⟩)
          let mkY (j : J) : PC.cells :=
            eC ⟨⟨cA, j.1.1⟩,
              ⟨j.2.1 * dB.len cB +
                (v.1 + (dB.len cB - shift ⟨cA, j.1.1⟩ % dB.len cB)) % dB.len cB, by
                have hlen_prod : lenC ⟨cA, j.1.1⟩ = wOther ⟨cA, j.1.1⟩ * dB.len cB := by
                  rw [hlenC_eq ⟨cA, j.1.1⟩, j.1.2]
                rw [hlen_prod]
                have hlt_v := Nat.mod_lt
                  (v.1 + (dB.len cB - shift ⟨cA, j.1.1⟩ % dB.len cB)) (dB.len_pos cB)
                nlinarith [j.2.2]⟩⟩
          have hsum_eq :
              (∑ y ∈ Finset.univ.filter (fun y : PC.cells ↦ mapB y = dB.cellEquiv ⟨cB, v⟩),
                ∑ y' ∈ Finset.univ.filter (fun y' : PC.cells ↦ mapB y' = dB.cellEquiv ⟨cB, vNext⟩),
                  C.mat y y') =
              ∑ j : J, wtC ⟨cA, j.1.1⟩ := by
            have hinner : ∀ y : PC.cells,
                (∑ y' ∈ Finset.univ.filter (fun y' : PC.cells ↦ mapB y' = dB.cellEquiv ⟨cB, vNext⟩),
                  C.mat y y') =
                if mapB (σC y) = dB.cellEquiv ⟨cB, vNext⟩
                then wtC (eC.symm y).1 else 0 := fun y ↦ by
              by_cases hσ_mem : mapB (σC y) = dB.cellEquiv ⟨cB, vNext⟩
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσ_mem h), Finset.sum_eq_single (σC y)]
                · simp [C]
                · intro y' _ hne; simp [C, hne]
                · intro hnotmem
                  exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (σC y), hσ_mem⟩) hnotmem
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_mem)]
                refine Finset.sum_eq_zero fun y' hy' ↦ ?_
                have hne : y' ≠ σC y := fun h ↦ hσ_mem (h ▸ (Finset.mem_filter.mp hy').2)
                simp [C, hne]
            simp_rw [hinner, ← Finset.sum_filter, Finset.filter_filter]
            refine (Finset.sum_bij (s := (Finset.univ : Finset J))
              (t := Finset.univ.filter (fun y : PC.cells ↦
                mapB y = dB.cellEquiv ⟨cB, v⟩ ∧ mapB (σC y) = dB.cellEquiv ⟨cB, vNext⟩))
              (fun j _ ↦ mkY j)
              (fun j _ ↦ by
                have hp_j := (hpair_iff (mkY j) (σC (mkY j))).mpr
                  ⟨rfl, j.1.1, j.1.2, j.2, eC.symm_apply_apply _⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_j.1, hp_j.2.1⟩)
              (fun j₁ _ j₂ _ heq ↦ by
                have hpair := eC.injective heq
                have hs_eq : j₁.1.1 = j₂.1.1 :=
                  eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst hpair)).2
                have hs_sub : j₁.1 = j₂.1 := Subtype.ext hs_eq
                rcases j₁ with ⟨s₁, r₁⟩; rcases j₂ with ⟨s₂, r₂⟩
                dsimp only at hs_sub; subst hs_sub
                congr 1; ext
                have hu_eq := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hpair).2)
                dsimp only at hu_eq
                have hmul_eq : r₁.1 * dB.len cB = r₂.1 * dB.len cB := by omega
                exact Nat.eq_of_mul_eq_mul_right (dB.len_pos cB) hmul_eq)
              (fun y hy ↦ by
                obtain ⟨_, s, hs, r', he⟩ := (hpair_iff y (σC y)).mp
                  ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).2.2, rfl⟩
                refine ⟨⟨⟨s, hs⟩, r'⟩, Finset.mem_univ _, ?_⟩
                dsimp only [mkY]; rw [← he, eC.apply_symm_apply])
              (fun j _ ↦ by dsimp only [mkY]; rw [eC.symm_apply_apply])).symm
          rw [hsum_eq, Fintype.sum_sigma]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcancel : ∀ s : { s : Fin (m cA) // cOf ⟨cA, s⟩ = cB },
              (wOther ⟨cA, s.1⟩ : ℝ) * wtC ⟨cA, s.1⟩ = z_sub cA s.1 / (w cB : ℝ) := fun s ↦ by
            rw [hwtC_eq ⟨cA, s.1⟩, s.2]
          simp_rw [hcancel]
          have hsub : (∑ i : { s : Fin (m cA) // cOf ⟨cA, s⟩ = cB }, z_sub cA i.1) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin (m cA) ↦ cOf ⟨cA, s⟩ = cB), z_sub cA s :=
            (Finset.sum_subtype _
              (fun s ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
              (fun s ↦ z_sub cA s)).symm
          have hfib' : (∑ s ∈ Finset.univ.filter (fun s : Fin (m cA) ↦ cOf ⟨cA, s⟩ = cB),
              z_sub cA s) = (w cB : ℝ) * dB.wt cB := by
            convert hfib_sum cB
          rw [← Finset.sum_div, hsub, hfib',
            mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hw_pos cB).ne')]
        · exact False.elim (hex ⟨cB, v, rfl, rfl⟩)
      · rw [dB.mat_eq]
        split_ifs with hex
        · generalize hex.choose = c', hex.choose_spec = hspec
          obtain ⟨v', h1, h2⟩ := hspec
          have hpair := dB.cellEquiv.injective h1
          have hc_eq : cB = c' := congrArg Sigma.fst hpair; subst hc_eq
          have hv_eq : v = v' := eq_of_heq (Sigma.mk.inj_iff.mp hpair).2; subst hv_eq
          exact absurd h2 hb'
        · symm; refine Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun y' hy' ↦ ?_
          by_cases hy'_eq : y' = σC y
          · subst hy'_eq
            have hy_eq : mapB y = dB.cellEquiv ⟨cB, v⟩ := (Finset.mem_filter.mp hy).2
            have hy'_eq' : mapB (σC y) = b' := (Finset.mem_filter.mp hy').2
            rw [hmap_step y] at hy'_eq'
            have h1 := dB.cellEquiv.injective hy_eq
            have hc_eq : cOf (eC.symm y).1 = cB := congrArg Sigma.fst h1
            have hv_eq : ((eC.symm y).2.1 + shift (eC.symm y).1) % dB.len cB = v.1 := by
              have hv_val : ∀ (c' : dB.ι) (hcc : c' = cB) (u' : Fin (dB.len c')),
                  u' ≍ v → u'.1 = v.1 := by
                rintro _ rfl u' hu'; exact congrArg Fin.val (eq_of_heq hu')
              have h2 := hv_val _ hc_eq _ (Sigma.mk.inj_iff.mp h1).2
              have : ∀ (c' : dB.ι) (hcc : c' = cB) (k : ℕ),
                  k % dB.len c' = v.1 → k % dB.len cB = v.1 := by rintro _ rfl _ hk; exact hk
              exact this _ hc_eq _ h2
            exfalso; apply hb'; rw [← hy'_eq']; symm
            refine dB.cellEquiv_congr hc_eq.symm _ _ ?_; dsimp only [vNext]
            have : ∀ (c' : dB.ι) (hcc : c' = cB) (k : ℕ),
                (k % dB.len c' + 1) % dB.len c' = (k % dB.len cB + 1) % dB.len cB := by
              rintro _ rfl _; rfl
            rw [this _ hc_eq, hv_eq]
          · dsimp only [C]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy'_eq
  let shift₀ (cs : CycC) : ℕ :=
    (dA.len cs.1 - off₀ (c0Of cs) % dA.len cs.1) % dA.len cs.1
  let shift₁ (cs : CycC) : ℕ :=
    (dA.len cs.1 - off₁ (c1Of cs) % dA.len cs.1) % dA.len cs.1
  have hq₀_mor := mkProjMor d₀ π₀ w₀ hw₀_pos c0Of hc0_proj
    (fun cs ↦ w₁ (c1Of cs)) (fun cs ↦ hw₁_pos _)
    (fun cs ↦ by
      have h1 := hw₀_mul (c0Of cs); rw [hc0_proj cs] at h1
      dsimp only [lenC, multC]; rw [h1]; ring)
    (fun cs ↦ by
      dsimp only [wtC, multC]; rw [Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (hw₀_pos _).ne', Nat.cast_ne_zero.mpr (hw₁_pos _).ne'])
    (fun c₀ ↦ by
      let t₀ (r : Fin (w₀ c₀)) : Finset (Fin (m (π₀ c₀))) :=
        Finset.univ.filter (fun s : Fin (m (π₀ c₀)) ↦ g₀ (π₀ c₀) s = ⟨⟨c₀, rfl⟩, r⟩)
      have hpart : (Finset.univ.filter (fun s : Fin (m (π₀ c₀)) ↦ c0Of ⟨π₀ c₀, s⟩ = c₀)) =
          (Finset.univ : Finset (Fin (w₀ c₀))).biUnion t₀ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, t₀]
        refine ⟨fun hs ↦ ?_, fun ⟨r, hr⟩ ↦ congrArg (fun x : Fib₀ (π₀ c₀) ↦ x.1.1) hr⟩
        rcases hx : g₀ (π₀ c₀) s with ⟨⟨c₀', hc₀'⟩, r⟩
        dsimp only [c0Of] at hs; rw [hx] at hs; dsimp only at hs; subst hs
        exact ⟨r, rfl⟩
      have hsum_eq : (∑ s ∈ Finset.univ.filter (fun s : Fin (m (π₀ c₀)) ↦ c0Of ⟨π₀ c₀, s⟩ = c₀),
            z_sub (π₀ c₀) s) =
          ∑ s ∈ (Finset.univ : Finset (Fin (w₀ c₀))).biUnion t₀, z_sub (π₀ c₀) s := by
        congr 1
      have hbi := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin (w₀ c₀)))) (t := t₀)
        (f := z_sub (π₀ c₀)) (fun r₁ _ r₂ _ hne ↦
          Finset.disjoint_filter.mpr fun s _ h1 h2 ↦
            hne (eq_of_heq (Sigma.mk.inj_iff.mp (h1.symm.trans h2)).2))
      have hterm : ∀ r ∈ (Finset.univ : Finset (Fin (w₀ c₀))),
          (∑ s ∈ t₀ r, z_sub (π₀ c₀) s) = d₀.wt c₀ := fun r _ ↦
        (hg₀_sum (π₀ c₀) ⟨⟨c₀, rfl⟩, r⟩).symm
      have hfin : (∑ r ∈ (Finset.univ : Finset (Fin (w₀ c₀))), ∑ s ∈ t₀ r, z_sub (π₀ c₀) s) =
          (w₀ c₀ : ℝ) * d₀.wt c₀ := by
        rw [Finset.sum_congr rfl hterm]; simp [Finset.sum_const, nsmul_eq_mul]
      convert hsum_eq.trans (hbi.trans hfin))
    shift₀
  have hq₁_mor := mkProjMor d₁ π₁ w₁ hw₁_pos c1Of hc1_proj
    (fun cs ↦ w₀ (c0Of cs)) (fun cs ↦ hw₀_pos _)
    (fun cs ↦ by
      have h1 := hw₁_mul (c1Of cs); rw [hc1_proj cs] at h1
      dsimp only [lenC, multC]; rw [h1]; ring)
    (fun cs ↦ by
      dsimp only [wtC, multC]; rw [Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (hw₀_pos _).ne', Nat.cast_ne_zero.mpr (hw₁_pos _).ne'])
    (fun c₁ ↦ by
      let t₁ (r : Fin (w₁ c₁)) : Finset (Fin (m (π₁ c₁))) :=
        Finset.univ.filter (fun s : Fin (m (π₁ c₁)) ↦ g₁ (π₁ c₁) s = ⟨⟨c₁, rfl⟩, r⟩)
      have hpart : (Finset.univ.filter (fun s : Fin (m (π₁ c₁)) ↦ c1Of ⟨π₁ c₁, s⟩ = c₁)) =
          (Finset.univ : Finset (Fin (w₁ c₁))).biUnion t₁ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, t₁]
        refine ⟨fun hs ↦ ?_, fun ⟨r, hr⟩ ↦ congrArg (fun x : Fib₁ (π₁ c₁) ↦ x.1.1) hr⟩
        rcases hx : g₁ (π₁ c₁) s with ⟨⟨c₁', hc₁'⟩, r⟩
        dsimp only [c1Of] at hs; rw [hx] at hs; dsimp only at hs; subst hs
        exact ⟨r, rfl⟩
      have hsum_eq : (∑ s ∈ Finset.univ.filter (fun s : Fin (m (π₁ c₁)) ↦ c1Of ⟨π₁ c₁, s⟩ = c₁),
            z_sub (π₁ c₁) s) =
          ∑ s ∈ (Finset.univ : Finset (Fin (w₁ c₁))).biUnion t₁, z_sub (π₁ c₁) s := by
        congr 1
      have hbi := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin (w₁ c₁)))) (t := t₁)
        (f := z_sub (π₁ c₁)) (fun r₁ _ r₂ _ hne ↦
          Finset.disjoint_filter.mpr fun s _ h1 h2 ↦
            hne (eq_of_heq (Sigma.mk.inj_iff.mp (h1.symm.trans h2)).2))
      have hterm : ∀ r ∈ (Finset.univ : Finset (Fin (w₁ c₁))),
          (∑ s ∈ t₁ r, z_sub (π₁ c₁) s) = d₁.wt c₁ := fun r _ ↦
        (hg₁_sum (π₁ c₁) ⟨⟨c₁, rfl⟩, r⟩).symm
      have hfin : (∑ r ∈ (Finset.univ : Finset (Fin (w₁ c₁))), ∑ s ∈ t₁ r, z_sub (π₁ c₁) s) =
          (w₁ c₁ : ℝ) * d₁.wt c₁ := by
        rw [Finset.sum_congr rfl hterm]; simp [Finset.sum_const, nsmul_eq_mul]
      convert hsum_eq.trans (hbi.trans hfin))
    shift₁
  let q₀ : C ⟶ B₀ := BalancedPartMatrixHom.mkOfIsBalancedMor _ hq₀_mor
  let q₁ : C ⟶ B₁ := BalancedPartMatrixHom.mkOfIsBalancedMor _ hq₁_mor
  refine ⟨⟨C, hC_cyc⟩, ⟨q₀⟩, ⟨q₁⟩, InducedCategory.hom_ext ?_⟩
  apply BalancedPartMatrixHom.ext; intro y
  change p₀.toFun (q₀.toFun y) = p₁.toFun (q₁.toFun y)
  have hq₀_y : q₀.toFun y = d₀.cellEquiv ⟨c0Of (eC.symm y).1,
      ⟨((eC.symm y).2.1 + shift₀ (eC.symm y).1) % d₀.len (c0Of (eC.symm y).1),
        Nat.mod_lt _ (d₀.len_pos _)⟩⟩ := rfl
  have hq₁_y : q₁.toFun y = d₁.cellEquiv ⟨c1Of (eC.symm y).1,
      ⟨((eC.symm y).2.1 + shift₁ (eC.symm y).1) % d₁.len (c1Of (eC.symm y).1),
        Nat.mod_lt _ (d₁.len_pos _)⟩⟩ := rfl
  rw [hq₀_y, hq₁_y, hp₀_fin, hp₁_fin]
  have hdvd₀ : dA.len (π₀ (c0Of (eC.symm y).1)) ∣ d₀.len (c0Of (eC.symm y).1) := by
    rw [hw₀_mul]; exact dvd_mul_left _ _
  have hdvd₁ : dA.len (π₁ (c1Of (eC.symm y).1)) ∣ d₁.len (c1Of (eC.symm y).1) := by
    rw [hw₁_mul]; exact dvd_mul_left _ _
  refine dA.cellEquiv_congr ((hc0_proj _).trans (hc1_proj _).symm) _ _ ?_
  dsimp only
  conv_lhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd₀, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd₁, ← Nat.add_mod]
  have hcancel_off : ∀ (c' : dA.ι) (hcc : c' = (eC.symm y).1.1) (off_val : ℕ),
      (((eC.symm y).2.1 + (dA.len (eC.symm y).1.1 - off_val % dA.len (eC.symm y).1.1) %
        dA.len (eC.symm y).1.1) + off_val) % dA.len c' =
      (eC.symm y).2.1 % dA.len (eC.symm y).1.1 := by
    rintro _ rfl off_val
    have hn := dA.len_pos (eC.symm y).1.1
    have hlt := Nat.mod_lt off_val hn
    calc
      (((eC.symm y).2.1 + (dA.len (eC.symm y).1.1 - off_val % dA.len (eC.symm y).1.1) %
          dA.len (eC.symm y).1.1) + off_val) % dA.len (eC.symm y).1.1
        = ((eC.symm y).2.1 % dA.len (eC.symm y).1.1 +
            ((dA.len (eC.symm y).1.1 - off_val % dA.len (eC.symm y).1.1) +
              off_val % dA.len (eC.symm y).1.1) % dA.len (eC.symm y).1.1) %
            dA.len (eC.symm y).1.1 := by
          simp only [add_assoc, Nat.add_mod, Nat.mod_mod]
      _ = (eC.symm y).2.1 % dA.len (eC.symm y).1.1 := by
          rw [Nat.sub_add_cancel hlt.le, Nat.mod_self, add_zero, Nat.mod_mod]
  exact (hcancel_off _ (hc0_proj _) _).trans (hcancel_off _ (hc1_proj _) _).symm

end CycleAmalgamation

/-! ### 3. Strong Rokhlin Property for $\mathbb{Q}$-Like Measures and the Dichotomy -/

section DichotomyAndCorollaries

private noncomputable def oneCellPartition : ClopenPartition where
  cells := {⊤}
  nonempty_cells := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact Set.univ_nonempty
  pairwiseDisjoint := by simp
  iUnion_eq_univ := by simp

private noncomputable def trivialCyclePartMatrix {V : Set ℝ} (hV : IsGroupLike V)
    (μ : ProbabilityMeasure CantorSpace) : BalancedPartMatrix V μ where
  P := oneCellPartition
  mat := fun _ _ ↦ 1
  mem_V := fun _ _ ↦ hV.one_mem
  isBalanced := by
    have hcard : oneCellPartition.cells.card = 1 := Finset.card_singleton ⊤
    refine ⟨⟨fun _ _ ↦ zero_le_one, fun _ ↦ ?_⟩, ?_⟩
    · simp [Matrix.of_apply, hcard]
    · simp [Matrix.of_apply, hcard]
  compatible := by
    intro ⟨q, hq⟩
    have hq' : q = ⊤ := Finset.mem_singleton.mp hq
    subst hq'
    have hcard : oneCellPartition.cells.card = 1 := Finset.card_singleton ⊤
    simp [hcard]

private lemma isCyclePartMatrix_trivialCyclePartMatrix {V : Set ℝ} (hV : IsGroupLike V)
    (μ : ProbabilityMeasure CantorSpace) :
    IsCyclePartMatrix (trivialCyclePartMatrix hV μ) := fun q ↦
  ⟨q, zero_lt_one, fun q' _ ↦
    Subtype.ext ((Finset.mem_singleton.mp q'.2).trans (Finset.mem_singleton.mp q.2).symm)⟩

private noncomputable def toTrivialCyclePartMatrixHom {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (A : BalancedPartMatrix V μ) :
    A ⟶ trivialCyclePartMatrix hV μ := by
  let q₀ : oneCellPartition.cells := ⟨⊤, Finset.mem_singleton_self _⟩
  have huniq : ∀ q : oneCellPartition.cells, q = q₀ := fun ⟨x, hx⟩ ↦
    Subtype.ext (Finset.mem_singleton.mp hx)
  refine BalancedPartMatrixHom.mkOfIsBalancedMor (fun _ ↦ q₀) ⟨fun q ↦ ?_, fun q q' ↦ ?_⟩
  · rw [huniq q]
    obtain ⟨x⟩ := (inferInstance : Nonempty CantorSpace)
    obtain ⟨p, _, -⟩ := A.P.existsUnique_mem x
    exact ⟨p, rfl⟩
  · rw [huniq q, huniq q']
    simp only [Matrix.of_apply, trivialCyclePartMatrix]
    exact A.isBalanced.2.symm

/-- Directedness of the cycle partition matrix subcategory `\mathcal{C}_V` when `V` is
`ℚ`-like and `μ` is full and maximal with `clopenValuesSet μ = V`. -/
theorem isDirectedCat_cyclePartMatrix_of_isQLike {V : Set ℝ} (hV : IsQLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) :
    IsDirectedCat
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) := by
  have ham : HasAmalgamation
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) :=
    fun {A B₀ B₁} p₀ p₁ ↦ hasAmalgamation_cyclePartMatrix_of_isQLike hV hfull hmax hVμ p₀ p₁
  let T : ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix :=
    ⟨trivialCyclePartMatrix hV.1 μ, isCyclePartMatrix_trivialCyclePartMatrix hV.1 μ⟩
  intro B₀ B₁
  obtain ⟨C, q₀, q₁, _⟩ := ham (A := T) (B₀ := B₀) (B₁ := B₁)
    ⟨toTrivialCyclePartMatrixHom hV.1 B₀.obj⟩ ⟨toTrivialCyclePartMatrixHom hV.1 B₁.obj⟩
  exact ⟨C, ⟨q₀⟩, ⟨q₁⟩⟩

/-- Cofinal amalgamation of the cycle partition matrix subcategory `\mathcal{C}_V` when `V` is
`ℚ`-like and `μ` is full and maximal with `clopenValuesSet μ = V`. -/
theorem hasCofinalAmalgamation_cyclePartMatrix_of_isQLike {V : Set ℝ} (hV : IsQLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) :
    HasCofinalAmalgamation
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) := by
  have ham : HasAmalgamation
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) :=
    fun {A B₀ B₁} p₀ p₁ ↦ hasAmalgamation_cyclePartMatrix_of_isQLike hV hfull hmax hVμ p₀ p₁
  exact ⟨Set.univ, fun A ↦ ⟨A, Set.mem_univ _, ⟨𝟙 A⟩⟩,
    fun {A B₀ B₁} _ _ _ p₀ p₁ ↦
      let ⟨D, s₀, s₁, hcomm⟩ := ham p₀ p₁
      ⟨D, Set.mem_univ D, s₀, s₁, hcomm⟩⟩

/-- **Corollary 5.11 (`\label{co:GoodAmalg}`)**: If `V` is `ℚ`-like and `μ` is a good Borel
probability measure on `2^ℕ` with `clopenValuesSet μ = V`, then
`\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the strong Rokhlin property. -/
theorem hasStrongRokhlinProperty_of_isQLike {V : Set ℝ} (hV : IsQLike V)
    {μ : ProbabilityMeasure CantorSpace} (hgood : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    HasStrongRokhlinProperty (MeasurePreservingHomeo μ) := by
  have hmax : IsMaximalMeasure μ :=
    ((isGoodMeasure_iff_maximal_and_ultrahomogeneous hgood.1).mpr hgood).1
  have hdirC := isDirectedCat_cyclePartMatrix_of_isQLike hV hgood.1 hmax hVμ
  have hcamC := hasCofinalAmalgamation_cyclePartMatrix_of_isQLike hV hgood.1 hmax hVμ
  exact hasStrongRokhlinProperty_of_isDirectedCat_and_hasWeakAmalgamation hV.1 hgood hVμ
    (isDirectedCat_balancedPartMatrix_of_cycle hV.1 hgood.1 hmax hVμ hdirC)
    (hasWeakAmalgamation_balancedPartMatrix_of_cycle_cofinal hV.1 hgood.1 hmax hVμ hcamC)

/-- **Lemma 5.9 (`\label{lem:Q-in-V}`)**: Let `V` be a group-like set and `μ` a good Borel
probability measure on `2^ℕ` with `clopenValuesSet μ = V`. Then `V` is `ℚ`-like if and only if
`ℚ ∩ [0, 1] ⊆ V` and `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the Rokhlin property. -/
theorem isQLike_iff_rat_subset_and_hasRokhlinProperty {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hgood : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    IsQLike V ↔
      (Icc (0 : ℝ) 1 ∩ Set.range (Rat.cast : ℚ → ℝ) ⊆ V ∧
        HasRokhlinProperty (MeasurePreservingHomeo μ)) := by
  refine ⟨fun hVQ ↦ ⟨?_, (hasStrongRokhlinProperty_of_isQLike hVQ hgood hVμ).hasRokhlinProperty⟩,
    fun ⟨hQsub, hrok⟩ ↦ ?_⟩
  · rintro _ ⟨hqIcc, q, rfl⟩
    rcases hVQ with ⟨_, W, hVW⟩
    rw [hVW]
    refine ⟨hqIcc, ?_⟩
    have h1W : (1 : ℝ) ∈ W := (hVW ▸ hV.one_mem).2
    have hsmul : q • (1 : ℝ) ∈ W := W.smul_mem q h1W
    simpa [Rat.smul_def] using hsmul
  · by_contra hnotQ
    exact not_hasRokhlinProperty_of_rat_subset_not_isQLike hV hQsub hnotQ hgood hVμ hrok

/-- **Proposition 5.12 (`\label{pro:dychotomy-dense}`)**: Dichotomy for rescaled group-like sets
`V_a = { v / a | v ∈ V } ∩ [0, 1]` (`a ∈ V`, `0 < a`):
1. If `V` is `ℚ`-like, then `\mathrm{Homeo}(2^{\mathbb{N}}, \mu_a)` has the strong Rokhlin
   property for every positive `a ∈ V`.
2. If `V` is not `ℚ`-like, then for every `b ∈ V` with `b < 1` and `n > 1` such that `b / n ∉ V`,
   and every `c ∈ V ∩ [b / n, 1 / n]`, the group `\mathrm{Homeo}(2^{\mathbb{N}}, \mu_{nc})`
   fails the Rokhlin property, and consequently `\mathrm{Homeo}(2^{\mathbb{N}}, \mu_a)` fails the
   Rokhlin property for `a ∈ V ∩ (0, 1)` arbitrarily close to `1`. -/
theorem dichotomy_rescaledValues_rokhlin {V : Set ℝ} (hV : IsGroupLike V) :
    (IsQLike V → ∀ a ∈ V, 0 < a →
      ∀ (μ_a : ProbabilityMeasure CantorSpace), IsGoodMeasure μ_a →
        clopenValuesSet μ_a = rescaledValues V a →
        HasStrongRokhlinProperty (MeasurePreservingHomeo μ_a)) ∧
    (¬ IsQLike V →
      (∀ b ∈ V, b < 1 → ∀ n : ℕ, 1 < n → b / (n : ℝ) ∉ V →
        ∀ c ∈ V ∩ Icc (b / (n : ℝ)) (1 / (n : ℝ)),
          let a := (n : ℝ) * c
          a ∈ V ∧ 0 < a ∧
            ∀ (μ_a : ProbabilityMeasure CantorSpace), IsGoodMeasure μ_a →
              clopenValuesSet μ_a = rescaledValues V a →
              ¬ HasRokhlinProperty (MeasurePreservingHomeo μ_a)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ a ∈ V, 1 - ε < a ∧ a < 1 ∧
        ∀ (μ_a : ProbabilityMeasure CantorSpace), IsGoodMeasure μ_a →
          clopenValuesSet μ_a = rescaledValues V a →
          ¬ HasRokhlinProperty (MeasurePreservingHomeo μ_a))) := by
  refine ⟨fun hVQ a ha ha_pos μ_a hgood_a hVμ_a ↦
    hasStrongRokhlinProperty_of_isQLike (isQLike_rescaledValues hVQ ha ha_pos) hgood_a hVμ_a,
    fun hnotQ ↦ ?_⟩
  have hpart2a :
      ∀ b ∈ V, b < 1 → ∀ n : ℕ, 1 < n → b / (n : ℝ) ∉ V →
        ∀ c ∈ V ∩ Icc (b / (n : ℝ)) (1 / (n : ℝ)),
          let a := (n : ℝ) * c
          a ∈ V ∧ 0 < a ∧
            ∀ (μ_a : ProbabilityMeasure CantorSpace), IsGoodMeasure μ_a →
              clopenValuesSet μ_a = rescaledValues V a →
              ¬ HasRokhlinProperty (MeasurePreservingHomeo μ_a) := by
    rintro b hbV hb1 n hn1 hbn_not c ⟨hcV, hc_lo, hc_hi⟩
    dsimp only
    have hb0 : 0 < b := lt_of_le_of_ne (hV.nonneg hbV) fun h ↦
      hbn_not (by simpa [← h] using hV.zero_mem)
    have hn_pos_nat : 0 < n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hc_pos : 0 < c := lt_of_lt_of_le (div_pos hb0 hn_pos) hc_lo
    have ha_pos : 0 < (n : ℝ) * c := mul_pos hn_pos hc_pos
    have ha_le1 : (n : ℝ) * c ≤ 1 := by
      have h1 := (mul_le_mul_iff_of_pos_left hn_pos).mpr hc_hi
      rwa [mul_one_div_cancel hn_ne] at h1
    have haV : (n : ℝ) * c ∈ V := hV.nsmul_mem_of_le_one hcV ha_le1
    refine ⟨haV, ha_pos, fun μ_a hgood_a hVμ_a hrok ↦ ?_⟩
    have h1n_Va : (1 : ℝ) / (n : ℝ) ∈ rescaledValues V ((n : ℝ) * c) := by
      have heq : c / ((n : ℝ) * c) = (1 : ℝ) / (n : ℝ) := by field_simp [hc_pos.ne', hn_ne]
      have hle_nc : c ≤ (n : ℝ) * c :=
        le_mul_of_one_le_left hc_pos.le (by exact_mod_cast hn_pos_nat)
      rw [← heq]
      exact div_mem_rescaledValues ha_pos hcV hc_pos.le hle_nc
    have hba_le : b ≤ (n : ℝ) * c := by
      have h1 := (mul_le_mul_iff_of_pos_left hn_pos).mpr hc_lo
      rwa [mul_div_cancel₀ _ hn_ne] at h1
    have hba_Va : b / ((n : ℝ) * c) ∈ rescaledValues V ((n : ℝ) * c) :=
      div_mem_rescaledValues ha_pos hbV hb0.le hba_le
    have hdiv := div_nat_mem_of_hasRokhlinProperty hgood_a hrok hn_pos_nat
      (hVμ_a.symm ▸ h1n_Va) (hVμ_a.symm ▸ hba_Va)
    rw [hVμ_a, mem_rescaledValues_iff] at hdiv
    obtain ⟨⟨v, hvV, hveq⟩, -, -⟩ := hdiv
    have hbn_eq : v = b / (n : ℝ) := by
      have h1 : (v / ((n : ℝ) * c)) * ((n : ℝ) * c) =
          ((b / ((n : ℝ) * c)) / (n : ℝ)) * ((n : ℝ) * c) := congrArg (· * ((n : ℝ) * c)) hveq
      calc
        v = (v / ((n : ℝ) * c)) * ((n : ℝ) * c) := (div_mul_cancel₀ v ha_pos.ne').symm
        _ = ((b / ((n : ℝ) * c)) / (n : ℝ)) * ((n : ℝ) * c) := h1
        _ = b / (n : ℝ) := by field_simp [hc_pos.ne', hn_ne]
    exact hbn_not (hbn_eq ▸ hvV)
  refine ⟨hpart2a, fun ε hε ↦ ?_⟩
  obtain ⟨b, hbV, hb0, hb1, n, hn1, hbn_not⟩ :=
    exists_not_div_nat_mem_of_not_isQLike hV hnotQ
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let x₀ : ℝ := max (b / (n : ℝ)) ((1 - ε) / (n : ℝ))
  let y₀ : ℝ := (1 : ℝ) / (n : ℝ)
  have hx₀_nonneg : 0 ≤ x₀ :=
    le_of_lt (lt_of_lt_of_le (div_pos hb0 hn_pos) (le_max_left _ _))
  have hx₀_lt_y₀ : x₀ < y₀ :=
    max_lt (div_lt_div_of_pos_right hb1 hn_pos)
      (div_lt_div_of_pos_right (by linarith) hn_pos)
  have hy₀_le1 : y₀ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn_pos_nat) hn_pos.le
  obtain ⟨c, hcV, hcx₀, hcy₀⟩ := hV.exists_mem_Ioo hx₀_nonneg hx₀_lt_y₀ hy₀_le1
  have hc_Icc : c ∈ V ∩ Icc (b / (n : ℝ)) (1 / (n : ℝ)) :=
    ⟨hcV, (le_max_left _ _).trans hcx₀.le, hcy₀.le⟩
  obtain ⟨haV, _, hnot_rok⟩ := hpart2a b hbV hb1 n hn1 hbn_not c hc_Icc
  refine ⟨(n : ℝ) * c, haV, ?_, ?_, hnot_rok⟩
  · have h1 : (1 - ε) / (n : ℝ) < c := lt_of_le_of_lt (le_max_right _ _) hcx₀
    have h2 := (mul_lt_mul_iff_of_pos_left hn_pos).mpr h1
    rwa [mul_div_cancel₀ _ hn_ne] at h2
  · have h1 := (mul_lt_mul_iff_of_pos_left hn_pos).mpr hcy₀
    rwa [mul_one_div_cancel hn_ne] at h1

end DichotomyAndCorollaries

end Papers.arxiv_2501_17098
