module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.TIPGRhoKernel

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Finite-Grid EBM Duality, Farkas Separation, and Locally Lipschitz Extension

Proves Mochon's dual existence theorem for unbalanced time-independent point games directly for
every bias `z ∈ (0, 1)` and tolerance `ε > 0`: there is a finite grid `G ⊂ [0, ∞)` containing
`0, 1, z + ε, 1 - z + ε` and horizontal/vertical EBM functions `H, V : ℝ → ℝ → ℝ` on `G × G`
summing to `δ_{(z + ε, 1 - z + ε)} - (1 - z) δ_{(0, 1)} - z δ_{(1, 0)}`.

The proof combines:
1. Finite-grid closedness of `C_H(G) + C_V(G)` (from `C_H(G) ∩ (-C_V(G)) = {0}`) and Hahn–Banach
   separation (`geometric_hahn_banach_point_closed`).
2. Elementary 2-point and 3-point EBM inequalities giving monotonicity, concavity, uniform bounds
   on `(D × D) \ {(0, 0)}` under the normalization `(1 - z) F(0, 1) + z F(1, 0) = 0, F(1, 1) = 1`,
   and constancy from any two equal positive values.
3. Diagonal subsequence extraction (`isCompact_univ_pi` + `IsCompact.tendsto_subseq`), locally
   Lipschitz continuous extension to `(0, ∞) × (0, ∞)`, and `separately_opMon_antidiag_concave`.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators
open Set Filter Topology

public section

lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-! ### Part 1: Elementary 2-Point and 3-Point EBM Dual Inequalities -/

/-- A real function `g` is in the finite-grid EBM dual cone on `G` if `∑_{x ∈ G} f(x) g(x) ≥ 0`
for every `f` satisfying `IsEBM G f`. -/
@[expose] def IsDualEBM (G : Finset ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, IsEBM G f → 0 ≤ ∑ x ∈ G, f x * g x

lemma isDualEBM_mono {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x) {g : ℝ → ℝ}
    (hg : IsDualEBM G g) {a b : ℝ} (ha : a ∈ G) (hb : b ∈ G) (hab : a ≤ b) :
    g a ≤ g b := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  let f : ℝ → ℝ := fun x => if x = b then 1 else if x = a then -1 else 0
  have hba : b ≠ a := hlt.ne'
  have hsum_val : ∀ h : ℝ → ℝ, ∑ x ∈ G, f x * h x = h b - h a := by
    intro h
    have hsub : ({b, a} : Finset ℝ) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hba]
      simp [f, hba.symm]; ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [f, hx.1, hx.2]
  have hebm : IsEBM G f := by
    refine ⟨?_, ?_⟩
    · simpa using hsum_val (fun _ => 1)
    · intro lam hlam
      have hrewrite : ∑ x ∈ G, f x / (x + lam) = 1 / (b + lam) - 1 / (a + lam) := by
        simpa [div_eq_mul_inv] using hsum_val (fun x => (x + lam)⁻¹)
      rw [hrewrite]
      have ha0 : 0 < a + lam := by linarith [hG a ha]
      have hb0 : 0 < b + lam := by linarith [hG b hb]
      have hdiff : 1 / (b + lam) - 1 / (a + lam) = -(b - a) / ((b + lam) * (a + lam)) := by
        field_simp; ring
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hge := hg f hebm
  rw [hsum_val g] at hge
  linarith

lemma isDualEBM_concave {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x) {g : ℝ → ℝ}
    (hg : IsDualEBM G g) {a b c : ℝ} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G)
    (hab : a < b) (hbc : b < c) :
    (c - b) * g a + (b - a) * g c ≤ (c - a) * g b := by
  classical
  have hac : a < c := lt_trans hab hbc
  let f : ℝ → ℝ := fun x =>
    if x = a then -(c - b) else if x = b then c - a else if x = c then -(b - a) else 0
  have hsum_val : ∀ h : ℝ → ℝ,
      ∑ x ∈ G, f x * h x = -(c - b) * h a + (c - a) * h b - (b - a) * h c := by
    intro h
    have hsub : ({a, b, c} : Finset ℝ) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · have hab' : a ∉ ({b, c} : Finset ℝ) := by simp [hab.ne, hac.ne]
      rw [Finset.sum_insert hab', Finset.sum_pair hbc.ne]
      simp [f, hab.ne', hac.ne', hbc.ne']
      ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [f, hx.1, hx.2.1, hx.2.2]
  have hebm : IsEBM G f := by
    refine ⟨?_, ?_⟩
    · have := hsum_val (fun _ => 1)
      simp only [mul_one] at this
      linarith
    · intro lam hlam
      have hrewrite : ∑ x ∈ G, f x / (x + lam) =
          -(c - b) * (a + lam)⁻¹ + (c - a) * (b + lam)⁻¹ - (b - a) * (c + lam)⁻¹ := by
        simpa [div_eq_mul_inv] using hsum_val (fun x => (x + lam)⁻¹)
      rw [hrewrite]
      have ha0 : 0 < a + lam := by linarith [hG a ha]
      have hb0 : 0 < b + lam := by linarith [hG b hb]
      have hc0 : 0 < c + lam := by linarith [hG c hc]
      have hid : -(c - b) * (a + lam)⁻¹ + (c - a) * (b + lam)⁻¹ - (b - a) * (c + lam)⁻¹ =
          -((b - a) * (c - b) * (c - a)) / ((a + lam) * (b + lam) * (c + lam)) := by
        field_simp; ring
      rw [hid]
      have hnum : 0 < (b - a) * (c - b) * (c - a) := by
        have : 0 < b - a := by linarith
        have : 0 < c - b := by linarith
        have : 0 < c - a := by linarith
        positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hge := hg f hebm
  rw [hsum_val g] at hge
  linarith

lemma isDualEBM_mobius_three_pt {G : Finset ℝ} {g : ℝ → ℝ}
    (hg : IsDualEBM G g) {a b c : ℝ} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G)
    (ha0 : 0 < a) (hab : a < b) (hbc : b < c) :
    a * (c - b) * (g b - g a) ≤ c * (b - a) * (g c - g b) := by
  classical
  have hac : a < c := lt_trans hab hbc
  let f : ℝ → ℝ := fun x =>
    if x = a then a * (c - b)
    else if x = b then -(b * (c - a))
    else if x = c then c * (b - a)
    else 0
  have hsum_val : ∀ h : ℝ → ℝ,
      ∑ x ∈ G, f x * h x = a * (c - b) * h a - b * (c - a) * h b + c * (b - a) * h c := by
    intro h
    have hsub : ({a, b, c} : Finset ℝ) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · have hab' : a ∉ ({b, c} : Finset ℝ) := by simp [hab.ne, hac.ne]
      rw [Finset.sum_insert hab', Finset.sum_pair hbc.ne]
      simp [f, hab.ne', hac.ne', hbc.ne']
      ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [f, hx.1, hx.2.1, hx.2.2]
  have hebm : IsEBM G f := by
    refine ⟨?_, ?_⟩
    · have := hsum_val (fun _ => 1)
      simp only [mul_one] at this
      linarith
    · intro lam hlam
      have hrewrite : ∑ x ∈ G, f x / (x + lam) =
          a * (c - b) * (a + lam)⁻¹ - b * (c - a) * (b + lam)⁻¹ +
            c * (b - a) * (c + lam)⁻¹ := by
        simpa [div_eq_mul_inv] using hsum_val (fun x => (x + lam)⁻¹)
      rw [hrewrite]
      have ha' : 0 < a + lam := by linarith
      have hb' : 0 < b + lam := by linarith
      have hc' : 0 < c + lam := by linarith
      have hid : a * (c - b) * (a + lam)⁻¹ - b * (c - a) * (b + lam)⁻¹ +
            c * (b - a) * (c + lam)⁻¹ =
          -(lam * (b - a) * (c - b) * (c - a)) / ((a + lam) * (b + lam) * (c + lam)) := by
        field_simp; ring
      rw [hid]
      have hnum : 0 < lam * (b - a) * (c - b) * (c - a) := by
        have : 0 < b - a := by linarith
        have : 0 < c - b := by linarith
        have : 0 < c - a := by linarith
        positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hge := hg f hebm
  rw [hsum_val g] at hge
  nlinarith

lemma isDualEBM_const_pos_of_eq {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x) {g : ℝ → ℝ}
    (hg : IsDualEBM G g) {a b : ℝ} (ha : a ∈ G) (hb : b ∈ G) (ha0 : 0 < a) (hab : a < b)
    (heq : g a = g b) :
    ∀ x ∈ G, 0 < x → g x = g a := by
  intro x hx hx0
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have hle : g x ≤ g a := isDualEBM_mono hG hg hx ha hxa.le
    have hmob := isDualEBM_mobius_three_pt hg hx ha hb hx0 hxa hab
    rw [heq, sub_self, mul_zero] at hmob
    have hpos : 0 < x * (b - a) := mul_pos hx0 (sub_pos.mpr hab)
    have hge : g a ≤ g x := by nlinarith
    linarith
  · rfl
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · have h1 := isDualEBM_mono hG hg ha hx hax.le
      have h2 := isDualEBM_mono hG hg hx hb hxb.le
      linarith
    · exact heq.symm
    · have h1 := isDualEBM_mono hG hg hb hx hbx.le
      have hconc := isDualEBM_concave hG hg ha hb hx hab hbx
      rw [heq] at hconc
      have hba : 0 < b - a := sub_pos.mpr hab
      nlinarith

lemma isDualEBM_const_all_of_zero_eq {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x) {g : ℝ → ℝ}
    (hg : IsDualEBM G g) (h0 : (0 : ℝ) ∈ G) {b : ℝ} (hb : b ∈ G) (hb0 : 0 < b)
    (heq : g 0 = g b) :
    ∀ x ∈ G, g x = g 0 := by
  intro x hx
  have hx0 : 0 ≤ x := hG x hx
  rcases eq_or_lt_of_le hx0 with hxeq | hxpos
  · rw [← hxeq]
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · have h1 := isDualEBM_mono hG hg h0 hx hx0
      have h2 := isDualEBM_mono hG hg hx hb hxb.le
      linarith
    · exact heq.symm
    · have h1 := isDualEBM_mono hG hg hb hx hbx.le
      have hconc := isDualEBM_concave hG hg h0 hb hx hb0 hbx
      rw [heq] at hconc
      nlinarith

/-- Uniform 1D bounds on `g(x)` for `x > 0` in `G` given `A ≤ g(1)` and `g(2) ≤ B`. -/
lemma isDualEBM_pos_bounds {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x) {g : ℝ → ℝ}
    (hg : IsDualEBM G g) (h1 : (1 : ℝ) ∈ G) (h2 : (2 : ℝ) ∈ G)
    {A B : ℝ} (hA : A ≤ g 1) (hB : g 2 ≤ B) :
    ∀ x ∈ G, 0 < x →
      A - (2 / x) * (B - A) ≤ g x ∧ g x ≤ B + (x + 1) * (B - A) := by
  have hg12 : g 1 ≤ g 2 := isDualEBM_mono hG hg h1 h2 (by norm_num)
  have hBA : 0 ≤ B - A := by linarith
  intro x hx hx0
  by_cases hx1 : x ≤ 1
  · have hgx1 : g x ≤ g 1 := isDualEBM_mono hG hg hx h1 hx1
    have hupper : g x ≤ B + (x + 1) * (B - A) := by
      have : 0 ≤ (x + 1) * (B - A) := mul_nonneg (by linarith) hBA
      linarith
    refine ⟨?_, hupper⟩
    rcases eq_or_lt_of_le hx1 with rfl | hlt1
    · have : 0 ≤ (2 / (1 : ℝ)) * (B - A) := by positivity
      linarith
    · have hmob := isDualEBM_mobius_three_pt hg hx h1 h2 hx0 hlt1 (by norm_num)
      have hdiff : g 2 - g 1 ≤ B - A := by linarith
      have hstep : x * (g 1 - g x) ≤ 2 * (1 - x) * (B - A) := by nlinarith
      have hstep2 : x * (g 1 - g x) ≤ 2 * (B - A) := by nlinarith
      have hdiv : g 1 - g x ≤ (2 / x) * (B - A) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hx0]; linarith
      linarith
  · push Not at hx1
    have hg1x : g 1 ≤ g x := isDualEBM_mono hG hg h1 hx hx1.le
    have hlower : A - (2 / x) * (B - A) ≤ g x := by
      have : 0 ≤ (2 / x) * (B - A) := by positivity
      linarith
    refine ⟨hlower, ?_⟩
    by_cases hx2 : x ≤ 2
    · have hgx2 : g x ≤ g 2 := isDualEBM_mono hG hg hx h2 hx2
      have : 0 ≤ (x + 1) * (B - A) := mul_nonneg (by linarith) hBA
      linarith
    · push Not at hx2
      have hconc := isDualEBM_concave hG hg h1 h2 hx (by norm_num) hx2
      have hdiff : g 2 - g 1 ≤ B - A := by linarith
      nlinarith

/-! ### Part 2: Finite-Grid Closedness of `C_H(G) + C_V(G)` and Farkas Separation -/

/-- Horizontal EBM cone on finite grid `G`: `W : ↥G × ↥G → ℝ` whose rows are EBM on `G`. -/
@[expose] def horizCone (G : Finset ℝ) : Set (↥G × ↥G → ℝ) :=
  { W | ∀ y : ↥G,
      (∑ x : ↥G, W (x, y) = 0) ∧
      ∀ lam : ℝ, 0 < lam → ∑ x : ↥G, W (x, y) / ((x : ℝ) + lam) ≤ 0 }

/-- Vertical EBM cone on finite grid `G`: `W : ↥G × ↥G → ℝ` whose columns are EBM on `G`. -/
@[expose] def vertCone (G : Finset ℝ) : Set (↥G × ↥G → ℝ) :=
  { W | ∀ x : ↥G,
      (∑ y : ↥G, W (x, y) = 0) ∧
      ∀ lam : ℝ, 0 < lam → ∑ y : ↥G, W (x, y) / ((y : ℝ) + lam) ≤ 0 }

lemma horizCone_isClosed (G : Finset ℝ) : IsClosed (horizCone G) := by
  have heq : horizCone G =
      (⋂ y : ↥G, { W : ↥G × ↥G → ℝ | ∑ x : ↥G, W (x, y) = 0 }) ∩
      (⋂ y : ↥G, ⋂ lam : { lam : ℝ // 0 < lam },
        { W : ↥G × ↥G → ℝ | ∑ x : ↥G, W (x, y) / ((x : ℝ) + lam.1) ≤ 0 }) := by
    ext W
    simp only [horizCone, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun y => (h y).1, fun y lam => (h y).2 lam.1 lam.2⟩,
      fun ⟨h1, h2⟩ y => ⟨h1 y, fun lam hlam => h2 y ⟨lam, hlam⟩⟩⟩
  rw [heq]
  refine (isClosed_iInter (fun y => ?_)).inter
    (isClosed_iInter (fun y => isClosed_iInter (fun lam => ?_)))
  · exact isClosed_eq
      (continuous_finset_sum_real Finset.univ
        (fun x _ => continuous_apply (A := fun _ : ↥G × ↥G => ℝ) (x, y)))
      continuous_const
  · exact isClosed_le
      (continuous_finset_sum_real Finset.univ
        (fun x _ =>
          (continuous_apply (A := fun _ : ↥G × ↥G => ℝ) (x, y)).div_const ((x : ℝ) + lam.1)))
      continuous_const

lemma vertCone_isClosed (G : Finset ℝ) : IsClosed (vertCone G) := by
  have heq : vertCone G =
      (⋂ x : ↥G, { W : ↥G × ↥G → ℝ | ∑ y : ↥G, W (x, y) = 0 }) ∩
      (⋂ x : ↥G, ⋂ lam : { lam : ℝ // 0 < lam },
        { W : ↥G × ↥G → ℝ | ∑ y : ↥G, W (x, y) / ((y : ℝ) + lam.1) ≤ 0 }) := by
    ext W
    simp only [vertCone, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun x => (h x).1, fun x lam => (h x).2 lam.1 lam.2⟩,
      fun ⟨h1, h2⟩ x => ⟨h1 x, fun lam hlam => h2 x ⟨lam, hlam⟩⟩⟩
  rw [heq]
  refine (isClosed_iInter (fun x => ?_)).inter
    (isClosed_iInter (fun x => isClosed_iInter (fun lam => ?_)))
  · exact isClosed_eq
      (continuous_finset_sum_real Finset.univ
        (fun y _ => continuous_apply (A := fun _ : ↥G × ↥G => ℝ) (x, y)))
      continuous_const
  · exact isClosed_le
      (continuous_finset_sum_real Finset.univ
        (fun y _ =>
          (continuous_apply (A := fun _ : ↥G × ↥G => ℝ) (x, y)).div_const ((y : ℝ) + lam.1)))
      continuous_const

lemma horizCone_smul {G : Finset ℝ} {W : ↥G × ↥G → ℝ} (hW : W ∈ horizCone G)
    {c : ℝ} (hc : 0 ≤ c) : c • W ∈ horizCone G := by
  intro y
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hW y).1, mul_zero]
  · intro lam hlam
    have hrew : ∑ x : ↥G, (c • W) (x, y) / ((x : ℝ) + lam) =
        c * ∑ x : ↥G, W (x, y) / ((x : ℝ) + lam) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hc ((hW y).2 lam hlam)

lemma vertCone_smul {G : Finset ℝ} {W : ↥G × ↥G → ℝ} (hW : W ∈ vertCone G)
    {c : ℝ} (hc : 0 ≤ c) : c • W ∈ vertCone G := by
  intro x
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hW x).1, mul_zero]
  · intro lam hlam
    have hrew : ∑ y : ↥G, (c • W) (x, y) / ((y : ℝ) + lam) =
        c * ∑ y : ↥G, W (x, y) / ((y : ℝ) + lam) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hc ((hW x).2 lam hlam)

lemma horizCone_add {G : Finset ℝ} {W₁ W₂ : ↥G × ↥G → ℝ}
    (h1 : W₁ ∈ horizCone G) (h2 : W₂ ∈ horizCone G) : W₁ + W₂ ∈ horizCone G := by
  intro y
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, (h1 y).1, (h2 y).1, add_zero]
  · intro lam hlam
    have hrew : ∑ x : ↥G, (W₁ + W₂) (x, y) / ((x : ℝ) + lam) =
        (∑ x : ↥G, W₁ (x, y) / ((x : ℝ) + lam)) +
        (∑ x : ↥G, W₂ (x, y) / ((x : ℝ) + lam)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [Pi.add_apply, add_div]
    rw [hrew]
    linarith [(h1 y).2 lam hlam, (h2 y).2 lam hlam]

lemma vertCone_add {G : Finset ℝ} {W₁ W₂ : ↥G × ↥G → ℝ}
    (h1 : W₁ ∈ vertCone G) (h2 : W₂ ∈ vertCone G) : W₁ + W₂ ∈ vertCone G := by
  intro x
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, (h1 x).1, (h2 x).1, add_zero]
  · intro lam hlam
    have hrew : ∑ y : ↥G, (W₁ + W₂) (x, y) / ((y : ℝ) + lam) =
        (∑ y : ↥G, W₁ (x, y) / ((y : ℝ) + lam)) +
        (∑ y : ↥G, W₂ (x, y) / ((y : ℝ) + lam)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [Pi.add_apply, add_div]
    rw [hrew]
    linarith [(h1 x).2 lam hlam, (h2 x).2 lam hlam]

/-- Key transversality: `C_H(G) ∩ (-C_V(G)) = {0}` on any finite nonnegative grid `G`. -/
lemma horizCone_inter_neg_vertCone {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x)
    {W : ↥G × ↥G → ℝ} (hH : W ∈ horizCone G) (hV : -W ∈ vertCone G) : W = 0 := by
  classical
  have hcol0 : ∀ x : ↥G, ∑ y : ↥G, W (x, y) = 0 := by
    intro x
    have h := (hV x).1
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero] at h
    exact h
  have hstieltjes0 : ∀ y : ↥G, ∀ lam : ℝ, 0 < lam →
      ∑ x : ↥G, W (x, y) / ((x : ℝ) + lam) = 0 := by
    intro y lam hlam
    have htot : ∑ y' : ↥G, ∑ x : ↥G, W (x, y') / ((x : ℝ) + lam) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [← Finset.sum_div, hcol0 x, zero_div]
    have hle : ∀ y' ∈ (Finset.univ : Finset ↥G),
        ∑ x : ↥G, W (x, y') / ((x : ℝ) + lam) ≤ 0 := fun y' _ => (hH y').2 lam hlam
    have hge : ∀ y' ∈ (Finset.univ : Finset ↥G),
        0 ≤ -(∑ x : ↥G, W (x, y') / ((x : ℝ) + lam)) := fun y' hy' => neg_nonneg.mpr (hle y' hy')
    have hneg_tot : ∑ y' ∈ (Finset.univ : Finset ↥G),
        -(∑ x : ↥G, W (x, y') / ((x : ℝ) + lam)) = 0 := by
      rw [Finset.sum_neg_distrib, htot, neg_zero]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hneg_tot y (Finset.mem_univ y)
    linarith
  ext ⟨x0, y0⟩
  let P : Polynomial ℝ :=
    ∑ x : ↥G, Polynomial.C (W (x, y0)) *
      ∏ u ∈ (Finset.univ : Finset ↥G).erase x, (Polynomial.X + Polynomial.C (u : ℝ))
  have hP_eval : ∀ t : ℝ, P.eval t =
      ∑ x : ↥G, W (x, y0) * ∏ u ∈ (Finset.univ : Finset ↥G).erase x, (t + (u : ℝ)) := by
    intro t
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_mul, map_prod]
    simp [Polynomial.coe_evalRingHom]
  have hP_zero : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot P
    have hinf : Set.Infinite { t : ℝ | 0 < t } := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ) + 1) ?_ ?_
      · intro a b hab
        have : (a : ℝ) = (b : ℝ) := by linarith
        exact Nat.cast_injective this
      · intro n; change 0 < (n : ℝ) + 1; positivity
    refine hinf.mono (fun lam hlam => ?_)
    change P.eval lam = 0
    rw [hP_eval lam]
    have hprod_eq : ∀ x : ↥G,
        W (x, y0) * ∏ u ∈ (Finset.univ : Finset ↥G).erase x, (lam + (u : ℝ)) =
        (∏ u : ↥G, (lam + (u : ℝ))) * (W (x, y0) / ((x : ℝ) + lam)) := by
      intro x
      have hx_pos : 0 < (x : ℝ) + lam := by linarith [hG x.1 x.2, show 0 < lam from hlam]
      have hsplit : ∏ u : ↥G, (lam + (u : ℝ)) =
          (lam + (x : ℝ)) * ∏ u ∈ (Finset.univ : Finset ↥G).erase x, (lam + (u : ℝ)) :=
        (Finset.mul_prod_erase Finset.univ (fun u : ↥G => lam + (u : ℝ)) (Finset.mem_univ x)).symm
      rw [hsplit]
      have hne : (x : ℝ) + lam ≠ 0 := hx_pos.ne'
      have hcomm : lam + (x : ℝ) = (x : ℝ) + lam := add_comm _ _
      rw [hcomm]
      field_simp
    simp_rw [hprod_eq, ← Finset.mul_sum, hstieltjes0 y0 lam hlam, mul_zero]
  have heval0 : P.eval (-(x0 : ℝ)) = 0 := by rw [hP_zero, Polynomial.eval_zero]
  rw [hP_eval (-(x0 : ℝ))] at heval0
  have hsingle :
      ∑ x : ↥G, W (x, y0) * ∏ u ∈ (Finset.univ : Finset ↥G).erase x, (-(x0 : ℝ) + (u : ℝ)) =
      W (x0, y0) * ∏ u ∈ (Finset.univ : Finset ↥G).erase x0, (-(x0 : ℝ) + (u : ℝ)) := by
    refine Finset.sum_eq_single x0 (fun x _ hxne => ?_) (fun h => (h (Finset.mem_univ x0)).elim)
    have hx0_mem : x0 ∈ (Finset.univ : Finset ↥G).erase x :=
      Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ x0⟩
    have hprod0 : ∏ u ∈ (Finset.univ : Finset ↥G).erase x, (-(x0 : ℝ) + (u : ℝ)) = 0 :=
      Finset.prod_eq_zero hx0_mem (by ring)
    rw [hprod0, mul_zero]
  rw [hsingle] at heval0
  have hprod_ne : ∏ u ∈ (Finset.univ : Finset ↥G).erase x0, (-(x0 : ℝ) + (u : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun u hu => ?_)
    have hne : (u : ℝ) ≠ (x0 : ℝ) := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
    intro h0
    exact hne (by linarith)
  exact (mul_eq_zero.mp heval0).resolve_right hprod_ne

/-- Sum of horizontal and vertical EBM cones `K_G = C_H(G) + C_V(G)` on `↥G × ↥G → ℝ`. -/
@[expose] def sumCone (G : Finset ℝ) : Set (↥G × ↥G → ℝ) :=
  { W | ∃ H ∈ horizCone G, ∃ V ∈ vertCone G, W = H + V }

lemma sumCone_convex (G : Finset ℝ) : Convex ℝ (sumCone G) := by
  rintro _ ⟨H₁, hH₁, V₁, hV₁, rfl⟩ _ ⟨H₂, hH₂, V₂, hV₂, rfl⟩ a b ha hb _
  refine ⟨a • H₁ + b • H₂, horizCone_add (horizCone_smul hH₁ ha) (horizCone_smul hH₂ hb),
    a • V₁ + b • V₂, vertCone_add (vertCone_smul hV₁ ha) (vertCone_smul hV₂ hb), ?_⟩
  rw [smul_add, smul_add]
  abel

lemma sumCone_isClosed {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x) :
    IsClosed (sumCone G) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Wn W hWn hlim
  choose Hn hHn Vn hVn hsum using hWn
  have hHbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖Hn n‖ ≤ M := by
    by_contra hunb
    push Not at hunb
    have hex : ∀ k : ℕ, ∃ n : ℕ, ((k : ℝ) + 1) < ‖Hn n‖ := by
      intro k
      obtain ⟨n, hn⟩ := hunb ((k : ℝ) + 1) (by positivity)
      exact ⟨n, hn⟩
    choose nk hnk using hex
    let uk : ℕ → (↥G × ↥G → ℝ) := fun k => (‖Hn (nk k)‖)⁻¹ • Hn (nk k)
    let vk : ℕ → (↥G × ↥G → ℝ) := fun k => (‖Hn (nk k)‖)⁻¹ • Vn (nk k)
    have hnorm_pos : ∀ k : ℕ, 0 < ‖Hn (nk k)‖ := fun k =>
      lt_trans (by positivity : (0 : ℝ) < (k : ℝ) + 1) (hnk k)
    have huk_sphere : ∀ k : ℕ, uk k ∈ Metric.sphere (0 : ↥G × ↥G → ℝ) 1 := by
      intro k
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [uk]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm_pos k)),
        inv_mul_cancel₀ (hnorm_pos k).ne']
    have huk_mem : ∀ k : ℕ, uk k ∈ horizCone G := fun k =>
      horizCone_smul (hHn (nk k)) (inv_nonneg.mpr (hnorm_pos k).le)
    have hvk_mem : ∀ k : ℕ, vk k ∈ vertCone G := fun k =>
      vertCone_smul (hVn (nk k)) (inv_nonneg.mpr (hnorm_pos k).le)
    have hW_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖Wn n‖ ≤ C := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
      let S : Finset ℝ := insert (‖W‖ + 1) ((Finset.range (N + 1)).image (fun n => ‖Wn n‖))
      refine ⟨S.max' (Finset.insert_nonempty _ _), fun n => ?_⟩
      by_cases hn : n ≤ N
      · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
      · have hdist := hN n (by omega)
        rw [dist_eq_norm] at hdist
        have htri : ‖Wn n‖ ≤ ‖W‖ + 1 := by
          have := norm_sub_norm_le (Wn n) W
          linarith
        exact le_trans htri (Finset.le_max' S _ (Finset.mem_insert_self _ _))
    obtain ⟨C, hC⟩ := hW_bdd
    have hinv_zero : Tendsto (fun k : ℕ => (‖Hn (nk k)‖)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => inv_nonneg.mpr (hnorm_pos k).le) (fun k => ?_)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) (hnk k).le
    have huv_zero : Tendsto (fun k : ℕ => uk k + vk k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
        (by simpa using hinv_zero.mul_const (max C 0))
      have heq_sum : uk k + vk k = (‖Hn (nk k)‖)⁻¹ • Wn (nk k) := by
        dsimp only [uk, vk]; rw [← smul_add, ← hsum (nk k)]
      rw [heq_sum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm_pos k))]
      exact mul_le_mul_of_nonneg_left (le_trans (hC (nk k)) (le_max_left C 0))
        (inv_nonneg.mpr (hnorm_pos k).le)
    obtain ⟨u, hu_sphere, φ, hφ, hu_lim⟩ :=
      (isCompact_sphere (0 : ↥G × ↥G → ℝ) 1).tendsto_subseq huk_sphere
    have hv_lim : Tendsto (fun m => vk (φ m)) atTop (𝓝 (-u)) := by
      have hsub := (huv_zero.comp hφ.tendsto_atTop).sub hu_lim
      simpa [sub_eq_add_neg] using hsub
    have hu_H : u ∈ horizCone G :=
      (horizCone_isClosed G).mem_of_tendsto hu_lim (Eventually.of_forall (fun m => huk_mem (φ m)))
    have hu_V : -u ∈ vertCone G :=
      (vertCone_isClosed G).mem_of_tendsto hv_lim (Eventually.of_forall (fun m => hvk_mem (φ m)))
    have hu0 : u = 0 := horizCone_inter_neg_vertCone hG hu_H hu_V
    rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu_sphere
    norm_num at hu_sphere
  obtain ⟨M, _, hM⟩ := hHbdd
  have hHball : ∀ n, Hn n ∈ Metric.closedBall (0 : ↥G × ↥G → ℝ) M := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hM n
  obtain ⟨H, _, φ, hφ, hH_lim⟩ :=
    (isCompact_closedBall (0 : ↥G × ↥G → ℝ) M).tendsto_subseq hHball
  have hV_lim : Tendsto (fun m => Vn (φ m)) atTop (𝓝 (W - H)) := by
    have hrew : (fun m => Vn (φ m)) = fun m => Wn (φ m) - Hn (φ m) := by
      ext m p; have := congr_fun (hsum (φ m)) p; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    rw [hrew]
    exact (hlim.comp hφ.tendsto_atTop).sub hH_lim
  have hH_mem : H ∈ horizCone G :=
    (horizCone_isClosed G).mem_of_tendsto hH_lim (Eventually.of_forall (fun m => hHn (φ m)))
  have hV_mem : W - H ∈ vertCone G :=
    (vertCone_isClosed G).mem_of_tendsto hV_lim (Eventually.of_forall (fun m => hVn (φ m)))
  exact ⟨H, hH_mem, W - H, hV_mem, (add_sub_cancel H W).symm⟩

/-- Finite-grid Farkas separation: if `target ∉ sumCone G`, there is `F : ℝ → ℝ → ℝ` whose rows and
columns lie in `IsDualEBM G` and whose pairing with `target` is strictly negative. -/
lemma farkas_sumCone {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x)
    {target : ↥G × ↥G → ℝ} (hnot : target ∉ sumCone G) :
    ∃ F : ℝ → ℝ → ℝ,
      (∀ y ∈ G, IsDualEBM G (fun x => F x y)) ∧
      (∀ x ∈ G, IsDualEBM G (fun y => F x y)) ∧
      ∑ p : ↥G × ↥G, F p.1.1 p.2.1 * target p < 0 := by
  classical
  obtain ⟨L, u, hLt, hLK⟩ :=
    geometric_hahn_banach_point_closed (sumCone_convex G) (sumCone_isClosed hG) hnot
  let F : ℝ → ℝ → ℝ := fun x y =>
    if hx : x ∈ G then if hy : y ∈ G then L (Pi.single (⟨x, hx⟩, ⟨y, hy⟩) 1) else 0 else 0
  have hL_eq : ∀ W : ↥G × ↥G → ℝ, L W = ∑ p : ↥G × ↥G, F p.1.1 p.2.1 * W p := by
    intro W
    have hdecomp : W = ∑ p : ↥G × ↥G, W p • Pi.single p (1 : ℝ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
    simp [F, p.1.2, p.2.2]
  have h0_mem : (0 : ↥G × ↥G → ℝ) ∈ sumCone G := by
    refine ⟨0, ?_, 0, ?_, by simp⟩
    · intro y; exact ⟨by simp, fun lam _ => by simp⟩
    · intro x; exact ⟨by simp, fun lam _ => by simp⟩
  have hu_neg : u < 0 := by
    have := hLK 0 h0_mem
    rwa [map_zero] at this
  have hnonneg_K : ∀ W ∈ sumCone G, 0 ≤ L W := by
    intro W hW
    by_contra hlt
    push Not at hlt
    obtain ⟨H, hH, V, hV, rfl⟩ := hW
    let c : ℝ := (-u + 1) / (-(L (H + V)))
    have hc : 0 ≤ c := by
      have h1 : 0 < -u + 1 := by linarith
      have h2 : 0 < -(L (H + V)) := by linarith
      exact div_nonneg h1.le h2.le
    have hcW : c • (H + V) ∈ sumCone G :=
      ⟨c • H, horizCone_smul hH hc, c • V, vertCone_smul hV hc, smul_add c H V⟩
    have hgt := hLK (c • (H + V)) hcW
    rw [map_smul, smul_eq_mul] at hgt
    have hmul : c * L (H + V) = u - 1 := by
      dsimp only [c]
      have hne : L (H + V) ≠ 0 := hlt.ne
      field_simp; ring
    linarith
  refine ⟨F, ?_, ?_, ?_⟩
  · intro y hy f hf
    let W : ↥G × ↥G → ℝ := fun p => if p.2 = ⟨y, hy⟩ then f p.1.1 else 0
    have hW_H : W ∈ horizCone G := by
      intro y'
      by_cases hy' : y' = ⟨y, hy⟩
      · subst hy'
        refine ⟨?_, ?_⟩
        · simp only [W, ite_true]; rw [Finset.sum_coe_sort G]; exact hf.1
        · intro lam hlam
          simp only [W, ite_true]
          rw [Finset.sum_coe_sort G (fun x => f x / (x + lam))]
          exact hf.2 lam hlam
      · refine ⟨?_, ?_⟩ <;> simp [W, hy']
    have hW_K : W ∈ sumCone G :=
      ⟨W, hW_H, 0, fun x => ⟨by simp, fun lam _ => by simp⟩, (add_zero W).symm⟩
    have hge := hnonneg_K W hW_K
    rw [hL_eq W] at hge
    have hsum_W : ∑ p : ↥G × ↥G, F p.1.1 p.2.1 * W p = ∑ x ∈ G, f x * F x y := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : ↥G, ∑ y' : ↥G, F x.1 y'.1 * W (x, y') = f x.1 * F x.1 y := by
        intro x
        rw [Finset.sum_eq_single (⟨y, hy⟩ : ↥G)]
        · simp [W, mul_comm]
        · intro y' _ hy'ne; simp [W, hy'ne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      exact Finset.sum_coe_sort G (fun x => f x * F x y)
    rwa [hsum_W] at hge
  · intro x hx f hf
    let W : ↥G × ↥G → ℝ := fun p => if p.1 = ⟨x, hx⟩ then f p.2.1 else 0
    have hW_V : W ∈ vertCone G := by
      intro x'
      by_cases hx' : x' = ⟨x, hx⟩
      · subst hx'
        refine ⟨?_, ?_⟩
        · simp only [W, ite_true]; rw [Finset.sum_coe_sort G]; exact hf.1
        · intro lam hlam
          simp only [W, ite_true]
          rw [Finset.sum_coe_sort G (fun x => f x / (x + lam))]
          exact hf.2 lam hlam
      · refine ⟨?_, ?_⟩ <;> simp [W, hx']
    have hW_K : W ∈ sumCone G :=
      ⟨0, fun y => ⟨by simp, fun lam _ => by simp⟩, W, hW_V, (zero_add W).symm⟩
    have hge := hnonneg_K W hW_K
    rw [hL_eq W] at hge
    have hsum_W : ∑ p : ↥G × ↥G, F p.1.1 p.2.1 * W p = ∑ y ∈ G, f y * F x y := by
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ y : ↥G, ∑ x' : ↥G, F x'.1 y.1 * W (x', y) = f y.1 * F x y.1 := by
        intro y
        rw [Finset.sum_eq_single (⟨x, hx⟩ : ↥G)]
        · simp [W, mul_comm]
        · intro x' _ hx'ne; simp [W, hx'ne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      exact Finset.sum_coe_sort G (fun y => f y * F x y)
    rwa [hsum_W] at hge
  · rw [← hL_eq target]
    linarith

/-! ### Part 3: Normalization, Uniform Bounds, Continuous Extension & Contradiction -/

/-- Strict gap `F(1, 1) > (1 - z) F(0, 1) + z F(1, 0)` whenever `F` separates `δ_{(α, β)}` from
`(1 - z) δ_{(0, 1)} + z δ_{(1, 0)}` on a grid containing `0, 1, 2, α, β`. -/
lemma dual_strict_gap {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x)
    (h0 : (0 : ℝ) ∈ G) (h1 : (1 : ℝ) ∈ G) (h2 : (2 : ℝ) ∈ G)
    {z α β : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hα : α ∈ G) (hβ : β ∈ G)
    (hβ0 : 0 < β)
    {F : ℝ → ℝ → ℝ}
    (hRow : ∀ y ∈ G, IsDualEBM G (fun x => F x y))
    (hCol : ∀ x ∈ G, IsDualEBM G (fun y => F x y))
    (hsep : F α β < (1 - z) * F 0 1 + z * F 1 0) :
    (1 - z) * F 0 1 + z * F 1 0 < F 1 1 := by
  have h01 : F 0 1 ≤ F 1 1 := isDualEBM_mono hG (hRow 1 h1) h0 h1 zero_le_one
  have h10 : F 1 0 ≤ F 1 1 := isDualEBM_mono hG (hCol 1 h1) h0 h1 zero_le_one
  have hle : (1 - z) * F 0 1 + z * F 1 0 ≤ F 1 1 := by nlinarith
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hF01 : F 0 1 = F 1 1 := by nlinarith
    have hF10 : F 1 0 = F 1 1 := by nlinarith
    have hrow1 : ∀ x ∈ G, F x 1 = F 1 1 := fun x hx => by
      have := isDualEBM_const_all_of_zero_eq hG (hRow 1 h1) h0 h1 zero_lt_one hF01 x hx
      linarith
    have hcol1 : ∀ y ∈ G, F 1 y = F 1 1 := fun y hy => by
      have := isDualEBM_const_all_of_zero_eq hG (hCol 1 h1) h0 h1 zero_lt_one hF10 y hy
      linarith
    have hF02_le : F 0 2 ≤ F 1 2 := isDualEBM_mono hG (hRow 2 h2) h0 h1 zero_le_one
    have hF02_ge : F 0 1 ≤ F 0 2 := isDualEBM_mono hG (hCol 0 h0) h1 h2 (by norm_num)
    have hF02 : F 0 2 = F 1 1 := by linarith [hcol1 2 h2]
    have hcol0 : ∀ y ∈ G, 0 < y → F 0 y = F 1 1 := fun y hy hy0 => by
      have := isDualEBM_const_pos_of_eq hG (hCol 0 h0) h1 h2 zero_lt_one (by norm_num)
        (by linarith) y hy hy0
      linarith
    have hF0β : F 0 β = F 1 1 := hcol0 β hβ hβ0
    have hF1β : F 1 β = F 1 1 := hcol1 β hβ
    have hrowβ : ∀ x ∈ G, F x β = F 1 1 := fun x hx => by
      have := isDualEBM_const_all_of_zero_eq hG (hRow β hβ) h0 h1 zero_lt_one
        (by linarith) x hx
      linarith
    have hFαβ : F α β = F 1 1 := hrowβ α hα
    linarith
  · exact hlt

/-- Explicit uniform upper bound `|F(x, y)| ≤ B(x, y)` on `(G × G) \ {(0, 0)}` for any normalized
separating functional `F` with `(1 - z) F(0, 1) + z F(1, 0) = 0` and `F(1, 1) = 1`. -/
@[expose] noncomputable def unifBound (z x y : ℝ) : ℝ :=
  let C0 : ℝ := max (z / (1 - z)) ((1 - z) / z) + 1
  if x = 0 ∧ y = 0 then 0
  else if x = 0 then
    max |(-C0) - (2 / y) * ((2 + C0) - (-C0))| |(2 + C0) + (y + 1) * ((2 + C0) - (-C0))|
  else if y = 0 then
    max |(-C0) - (2 / x) * ((2 + C0) - (-C0))| |(2 + C0) + (x + 1) * ((2 + C0) - (-C0))|
  else
    let Ax : ℝ := 1 - (2 / x) * ((2 + C0) - 1)
    let Bx : ℝ := (4 + 3 * C0) + (x + 1) * ((4 + 3 * C0) - 1)
    max |Ax - (2 / y) * (Bx - Ax)| |Bx + (y + 1) * (Bx - Ax)|

lemma unifBound_nonneg (z x y : ℝ) : 0 ≤ unifBound z x y := by
  unfold unifBound
  split_ifs
  · exact le_rfl
  · exact le_trans (abs_nonneg _) (le_max_left _ _)
  · exact le_trans (abs_nonneg _) (le_max_left _ _)
  · exact le_trans (abs_nonneg _) (le_max_left _ _)

lemma abs_le_max_abs_of_Icc {v L U : ℝ} (hL : L ≤ v) (hU : v ≤ U) :
    |v| ≤ max |L| |U| := by
  rw [abs_le]
  constructor
  · have h1 : -|L| ≤ L := neg_abs_le L
    have h2 : |L| ≤ max |L| |U| := le_max_left _ _
    linarith
  · have h1 : U ≤ |U| := le_abs_self U
    have h2 : |U| ≤ max |L| |U| := le_max_right _ _
    linarith

lemma normalized_dual_unifBound {G : Finset ℝ} (hG : ∀ x ∈ G, 0 ≤ x)
    (h0 : (0 : ℝ) ∈ G) (h1 : (1 : ℝ) ∈ G) (h2 : (2 : ℝ) ∈ G)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    {F : ℝ → ℝ → ℝ}
    (hRow : ∀ y ∈ G, IsDualEBM G (fun x => F x y))
    (hCol : ∀ x ∈ G, IsDualEBM G (fun y => F x y))
    (hnorm0 : (1 - z) * F 0 1 + z * F 1 0 = 0)
    (hnorm1 : F 1 1 = 1) :
    ∀ x ∈ G, ∀ y ∈ G, ¬(x = 0 ∧ y = 0) → |F x y| ≤ unifBound z x y := by
  let C0 : ℝ := max (z / (1 - z)) ((1 - z) / z) + 1
  have hC0_pos : 0 < C0 := by
    have : 0 < z / (1 - z) := div_pos hz0 (sub_pos.mpr hz1)
    have : z / (1 - z) ≤ max (z / (1 - z)) ((1 - z) / z) := le_max_left _ _
    dsimp only [C0]; linarith
  have hF01_le : F 0 1 ≤ 1 :=
    le_trans (isDualEBM_mono hG (hRow 1 h1) h0 h1 zero_le_one) hnorm1.le
  have hF10_le : F 1 0 ≤ 1 :=
    le_trans (isDualEBM_mono hG (hCol 1 h1) h0 h1 zero_le_one) hnorm1.le
  have hF01_ge : -C0 ≤ F 0 1 := by
    have h1 : F 0 1 = -(z / (1 - z)) * F 1 0 := by
      have h1mz : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
      field_simp; linarith
    have h2 : -(z / (1 - z)) * 1 ≤ -(z / (1 - z)) * F 1 0 := by
      nlinarith [div_pos hz0 (sub_pos.mpr hz1)]
    have h3 : z / (1 - z) ≤ C0 := by
      dsimp only [C0]; linarith [le_max_left (z / (1 - z)) ((1 - z) / z)]
    linarith
  have hF10_ge : -C0 ≤ F 1 0 := by
    have h1 : F 1 0 = -((1 - z) / z) * F 0 1 := by
      have hz' : z ≠ 0 := hz0.ne'
      field_simp; linarith
    have h2 : -((1 - z) / z) * 1 ≤ -((1 - z) / z) * F 0 1 := by
      nlinarith [div_pos (sub_pos.mpr hz1) hz0]
    have h3 : (1 - z) / z ≤ C0 := by
      dsimp only [C0]; linarith [le_max_right (z / (1 - z)) ((1 - z) / z)]
    linarith
  have hF21_le : F 2 1 ≤ 2 + C0 := by
    have hc := isDualEBM_concave hG (hRow 1 h1) h0 h1 h2 zero_lt_one (by norm_num)
    linarith
  have hF12_le : F 1 2 ≤ 2 + C0 := by
    have hc := isDualEBM_concave hG (hCol 1 h1) h0 h1 h2 zero_lt_one (by norm_num)
    linarith
  have hF02_le : F 0 2 ≤ 2 + C0 :=
    le_trans (isDualEBM_mono hG (hRow 2 h2) h0 h1 zero_le_one) hF12_le
  have hF20_le : F 2 0 ≤ 2 + C0 :=
    le_trans (isDualEBM_mono hG (hCol 2 h2) h0 h1 zero_le_one) hF21_le
  have hF20_ge : -C0 ≤ F 2 0 :=
    le_trans hF10_ge (isDualEBM_mono hG (hRow 0 h0) h1 h2 (by norm_num))
  have hF22_le : F 2 2 ≤ 4 + 3 * C0 := by
    have hc := isDualEBM_concave hG (hCol 2 h2) h0 h1 h2 zero_lt_one (by norm_num)
    linarith
  intro x hx y hy hne
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : 0 < y := lt_of_le_of_ne (hG y hy) (fun h => hne ⟨rfl, h.symm⟩)
    obtain ⟨hL, hU⟩ := isDualEBM_pos_bounds hG (hCol 0 h0) h1 h2 hF01_ge hF02_le y hy hy0
    have hbd := abs_le_max_abs_of_Icc hL hU
    simpa [unifBound, C0, hy0.ne'] using hbd
  · have hxpos : 0 < x := lt_of_le_of_ne (hG x hx) (Ne.symm hx0)
    by_cases hy0 : y = 0
    · subst hy0
      obtain ⟨hL, hU⟩ := isDualEBM_pos_bounds hG (hRow 0 h0) h1 h2 hF10_ge hF20_le x hx hxpos
      have hbd := abs_le_max_abs_of_Icc hL hU
      simpa [unifBound, C0, hx0] using hbd
    · have hypos : 0 < y := lt_of_le_of_ne (hG y hy) (Ne.symm hy0)
      have hF12_ge : (1 : ℝ) ≤ F 1 2 :=
        le_trans hnorm1.symm.le (isDualEBM_mono hG (hCol 1 h1) h1 h2 (by norm_num))
      obtain ⟨hAx, _⟩ :=
        isDualEBM_pos_bounds hG (hRow 1 h1) h1 h2 hnorm1.symm.le hF21_le x hx hxpos
      obtain ⟨_, hBx⟩ :=
        isDualEBM_pos_bounds hG (hRow 2 h2) h1 h2 hF12_ge hF22_le x hx hxpos
      obtain ⟨hL, hU⟩ := isDualEBM_pos_bounds hG (hCol x hx) h1 h2 hAx hBx y hy hypos
      have hbd := abs_le_max_abs_of_Icc hL hU
      simpa [unifBound, C0, hx0, hy0] using hbd

/-- Locally Lipschitz continuous extension `F̄` on `(0, ∞) × (0, ∞)` of a monotone, separately
concave function `F` defined on a set `D ⊇ ℚ_{≥ 0}`. -/
@[expose] noncomputable def lowerRatExt (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ p q : ℚ, 0 < p ∧ (p : ℝ) ≤ x ∧ 0 < q ∧ (q : ℝ) ≤ y ∧ v = F (p : ℝ) (q : ℝ) }

lemma rat_dense_le {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    ∃ q : ℚ, 0 < q ∧ x - δ < (q : ℝ) ∧ (q : ℝ) ≤ x := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (x - δ) < x from max_lt hx (by linarith))
  refine ⟨q, ?_, ?_, hq2.le⟩
  · exact_mod_cast lt_of_le_of_lt (le_max_left 0 (x - δ)) hq1
  · exact lt_of_le_of_lt (le_max_right 0 (x - δ)) hq1

lemma lowerRatExt_props {D : Set ℝ} (hQ : ∀ q : ℚ, 0 < q → (q : ℝ) ∈ D)
    {F : ℝ → ℝ → ℝ}
    (hMonoX : ∀ y ∈ D, 0 < y → ∀ x₁ ∈ D, ∀ x₂ ∈ D, 0 < x₁ → x₁ ≤ x₂ → F x₁ y ≤ F x₂ y)
    (hMonoY : ∀ x ∈ D, 0 < x → ∀ y₁ ∈ D, ∀ y₂ ∈ D, 0 < y₁ → y₁ ≤ y₂ → F x y₁ ≤ F x y₂)
    (hConcX : ∀ y ∈ D, 0 < y → ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, 0 < a → a < b → b < c →
      (c - b) * F a y + (b - a) * F c y ≤ (c - a) * F b y)
    (hConcY : ∀ x ∈ D, 0 < x → ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, 0 < a → a < b → b < c →
      (c - b) * F x a + (b - a) * F x c ≤ (c - a) * F x b) :
    (∀ x ∈ D, ∀ y ∈ D, 0 < x → 0 < y → lowerRatExt F x y = F x y) ∧
    ContinuousOn (fun p : ℝ × ℝ => lowerRatExt F p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hMono2 : ∀ x₁ ∈ D, ∀ y₁ ∈ D, ∀ x₂ ∈ D, ∀ y₂ ∈ D,
      0 < x₁ → 0 < y₁ → x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂ :=
    fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx10 hy10 hx12 hy12 =>
      le_trans (hMonoX y₁ hy₁ hy10 x₁ hx₁ x₂ hx₂ hx10 hx12)
        (hMonoY x₂ hx₂ (lt_of_lt_of_le hx10 hx12) y₁ hy₁ y₂ hy₂ hy10 hy12)
  have hset_ne_bdd : ∀ x > 0, ∀ y > 0,
      { v : ℝ | ∃ p q : ℚ, 0 < p ∧ (p : ℝ) ≤ x ∧ 0 < q ∧ (q : ℝ) ≤ y ∧
          v = F (p : ℝ) (q : ℝ) }.Nonempty ∧
      BddAbove { v : ℝ | ∃ p q : ℚ, 0 < p ∧ (p : ℝ) ≤ x ∧ 0 < q ∧ (q : ℝ) ≤ y ∧
          v = F (p : ℝ) (q : ℝ) } := by
    intro x hx y hy
    obtain ⟨p0, hp0, _, hp0x⟩ := rat_dense_le hx hx
    obtain ⟨q0, hq0, _, hq0y⟩ := rat_dense_le hy hy
    obtain ⟨N, hN⟩ := exists_nat_gt (max x y)
    let M : ℚ := (N : ℚ) + 1
    have hM0 : (0 : ℚ) < M := by dsimp only [M]; positivity
    have hMx : x ≤ (M : ℝ) := by
      have : x ≤ max x y := le_max_left _ _
      push_cast [M]; linarith
    have hMy : y ≤ (M : ℝ) := by
      have : y ≤ max x y := le_max_right _ _
      push_cast [M]; linarith
    refine ⟨⟨F p0 q0, p0, q0, hp0, hp0x, hq0, hq0y, rfl⟩, ⟨F M M, ?_⟩⟩
    rintro v ⟨p, q, hp, hpx, hq, hqy, rfl⟩
    exact hMono2 p (hQ p hp) q (hQ q hq) M (hQ M hM0) M (hQ M hM0)
      (by exact_mod_cast hp) (by exact_mod_cast hq) (le_trans hpx hMx) (le_trans hqy hMy)
  have hLipD : ∀ (a b : ℚ), 0 < a → a < b →
      let L : ℝ := (F (b : ℝ) (b : ℝ) - F ((a / 2 : ℚ) : ℝ) ((a / 2 : ℚ) : ℝ)) / ((a / 2 : ℚ) : ℝ)
      0 ≤ L ∧
      ∀ x₁ ∈ D, ∀ y₁ ∈ D, ∀ x₂ ∈ D, ∀ y₂ ∈ D,
        (a : ℝ) ≤ x₁ → x₁ ≤ (b : ℝ) → (a : ℝ) ≤ y₁ → y₁ ≤ (b : ℝ) →
        (a : ℝ) ≤ x₂ → x₂ ≤ (b : ℝ) → (a : ℝ) ≤ y₂ → y₂ ≤ (b : ℝ) →
        F x₁ y₁ - F x₂ y₂ ≤ L * (max (x₁ - x₂) 0 + max (y₁ - y₂) 0) := by
    intro a b ha hab L
    have ha2 : (0 : ℚ) < a / 2 := by positivity
    have ha2_lt : ((a / 2 : ℚ) : ℝ) < (a : ℝ) := by
      have ha_r : (0 : ℝ) < a := by exact_mod_cast ha
      push_cast; linarith
    have ha2_pos : (0 : ℝ) < ((a / 2 : ℚ) : ℝ) := by exact_mod_cast ha2
    have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    have hL0 : 0 ≤ L := by
      refine div_nonneg (sub_nonneg.mpr ?_) ha2_pos.le
      exact hMono2 _ (hQ _ ha2) _ (hQ _ ha2) _ (hQ _ (lt_trans ha hab)) _ (hQ _ (lt_trans ha hab))
        ha2_pos ha2_pos (le_trans ha2_lt.le hab_r.le) (le_trans ha2_lt.le hab_r.le)
    refine ⟨hL0, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hax1 hx1b hay1 hy1b hax2 hx2b hay2 hy2b => ?_⟩
    have hstepX : F x₁ y₁ - F x₂ y₁ ≤ L * max (x₁ - x₂) 0 := by
      by_cases hle : x₁ ≤ x₂
      · have hm : F x₁ y₁ ≤ F x₂ y₁ := hMonoX y₁ hy₁ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hay1)
          x₁ hx₁ x₂ hx₂ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hax1) hle
        have hnn : 0 ≤ L * max (x₁ - x₂) 0 := mul_nonneg hL0 (le_max_right _ _)
        linarith
      · push Not at hle
        have hc := hConcX y₁ hy₁ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hay1)
          ((a / 2 : ℚ) : ℝ) (hQ _ ha2) x₂ hx₂ x₁ hx₁ ha2_pos (lt_of_lt_of_le ha2_lt hax2) hle
        have hgap : F x₂ y₁ - F ((a / 2 : ℚ) : ℝ) y₁ ≤
            F (b : ℝ) (b : ℝ) - F ((a / 2 : ℚ) : ℝ) ((a / 2 : ℚ) : ℝ) := by
          have h1 := hMono2 x₂ hx₂ y₁ hy₁ (b : ℝ) (hQ _ (lt_trans ha hab))
            (b : ℝ) (hQ _ (lt_trans ha hab)) (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hax2)
            (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hay1) hx2b hy1b
          have h2 := hMonoY ((a / 2 : ℚ) : ℝ) (hQ _ ha2) ha2_pos
            ((a / 2 : ℚ) : ℝ) (hQ _ ha2) y₁ hy₁ ha2_pos (le_trans ha2_lt.le hay1)
          linarith
        have hdenom : ((a / 2 : ℚ) : ℝ) ≤ x₂ - ((a / 2 : ℚ) : ℝ) := by
          have : (a : ℝ) - ((a / 2 : ℚ) : ℝ) = ((a / 2 : ℚ) : ℝ) := by push_cast; ring
          linarith
        have hslope : (F x₁ y₁ - F x₂ y₁) * ((a / 2 : ℚ) : ℝ) ≤
            (F (b : ℝ) (b : ℝ) - F ((a / 2 : ℚ) : ℝ) ((a / 2 : ℚ) : ℝ)) * (x₁ - x₂) := by
          have h1 : (F x₁ y₁ - F x₂ y₁) * (x₂ - ((a / 2 : ℚ) : ℝ)) ≤
              (F x₂ y₁ - F ((a / 2 : ℚ) : ℝ) y₁) * (x₁ - x₂) := by nlinarith
          have h2 : 0 ≤ F x₁ y₁ - F x₂ y₁ :=
            sub_nonneg.mpr (hMonoX y₁ hy₁ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hay1)
              x₂ hx₂ x₁ hx₁ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hax2) hle.le)
          nlinarith
        have hdiv : F x₁ y₁ - F x₂ y₁ ≤ L * (x₁ - x₂) := by
          dsimp only [L]
          rw [div_mul_eq_mul_div, le_div_iff₀ ha2_pos]; exact hslope
        rw [max_eq_left (sub_nonneg.mpr hle.le)]
        exact hdiv
    have hstepY : F x₂ y₁ - F x₂ y₂ ≤ L * max (y₁ - y₂) 0 := by
      by_cases hle : y₁ ≤ y₂
      · have hm : F x₂ y₁ ≤ F x₂ y₂ := hMonoY x₂ hx₂ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hax2)
          y₁ hy₁ y₂ hy₂ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hay1) hle
        have hnn : 0 ≤ L * max (y₁ - y₂) 0 := mul_nonneg hL0 (le_max_right _ _)
        linarith
      · push Not at hle
        have hc := hConcY x₂ hx₂ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hax2)
          ((a / 2 : ℚ) : ℝ) (hQ _ ha2) y₂ hy₂ y₁ hy₁ ha2_pos (lt_of_lt_of_le ha2_lt hay2) hle
        have hgap : F x₂ y₂ - F x₂ ((a / 2 : ℚ) : ℝ) ≤
            F (b : ℝ) (b : ℝ) - F ((a / 2 : ℚ) : ℝ) ((a / 2 : ℚ) : ℝ) := by
          have h1 := hMono2 x₂ hx₂ y₂ hy₂ (b : ℝ) (hQ _ (lt_trans ha hab))
            (b : ℝ) (hQ _ (lt_trans ha hab)) (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hax2)
            (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hay2) hx2b hy2b
          have h2 := hMonoX ((a / 2 : ℚ) : ℝ) (hQ _ ha2) ha2_pos
            ((a / 2 : ℚ) : ℝ) (hQ _ ha2) x₂ hx₂ ha2_pos (le_trans ha2_lt.le hax2)
          linarith
        have hdenom : ((a / 2 : ℚ) : ℝ) ≤ y₂ - ((a / 2 : ℚ) : ℝ) := by
          have : (a : ℝ) - ((a / 2 : ℚ) : ℝ) = ((a / 2 : ℚ) : ℝ) := by push_cast; ring
          linarith
        have hslope : (F x₂ y₁ - F x₂ y₂) * ((a / 2 : ℚ) : ℝ) ≤
            (F (b : ℝ) (b : ℝ) - F ((a / 2 : ℚ) : ℝ) ((a / 2 : ℚ) : ℝ)) * (y₁ - y₂) := by
          have h1 : (F x₂ y₁ - F x₂ y₂) * (y₂ - ((a / 2 : ℚ) : ℝ)) ≤
              (F x₂ y₂ - F x₂ ((a / 2 : ℚ) : ℝ)) * (y₁ - y₂) := by nlinarith
          have h2 : 0 ≤ F x₂ y₁ - F x₂ y₂ :=
            sub_nonneg.mpr (hMonoY x₂ hx₂ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hax2)
              y₂ hy₂ y₁ hy₁ (lt_of_lt_of_le (lt_trans ha2_pos ha2_lt) hay2) hle.le)
          nlinarith
        have hdiv : F x₂ y₁ - F x₂ y₂ ≤ L * (y₁ - y₂) := by
          dsimp only [L]
          rw [div_mul_eq_mul_div, le_div_iff₀ ha2_pos]; exact hslope
        rw [max_eq_left (sub_nonneg.mpr hle.le)]
        exact hdiv
    linarith
  constructor
  · intro x hx y hy hx0 hy0
    obtain ⟨hne, hbdd⟩ := hset_ne_bdd x hx0 y hy0
    apply le_antisymm
    · refine csSup_le hne ?_
      rintro v ⟨p, q, hp, hpx, hq, hqy, rfl⟩
      exact hMono2 p (hQ p hp) q (hQ q hq) x hx y hy
        (by exact_mod_cast hp) (by exact_mod_cast hq) hpx hqy
    · obtain ⟨a, ha0, ha_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min x y / 2 by positivity)
      have ha_q : (0 : ℚ) < a := by exact_mod_cast ha0
      obtain ⟨N, hN⟩ := exists_nat_gt (max x y)
      let b : ℚ := (N : ℚ) + 1
      have hxb : x ≤ (b : ℝ) := by push_cast [b]; linarith [le_max_left x y]
      have hyb : y ≤ (b : ℝ) := by push_cast [b]; linarith [le_max_right x y]
      have hax : (a : ℝ) < x := lt_of_lt_of_le ha_lt (by linarith [min_le_left x y])
      have hay : (a : ℝ) < y := lt_of_lt_of_le ha_lt (by linarith [min_le_right x y])
      have hab : a < b := by exact_mod_cast lt_of_lt_of_le hax hxb
      obtain ⟨hL0, hLip⟩ := hLipD a b ha_q hab
      let L : ℝ := (F (b : ℝ) (b : ℝ) - F ((a / 2 : ℚ) : ℝ) ((a / 2 : ℚ) : ℝ)) / ((a / 2 : ℚ) : ℝ)
      by_contra hlt
      push Not at hlt
      let η : ℝ := F x y - lowerRatExt F x y
      have hη : 0 < η := sub_pos.mpr hlt
      let δ : ℝ := min (min (x - a) (y - a)) (η / (2 * (L + 1)))
      have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hax) (sub_pos.mpr hay)) (by positivity)
      obtain ⟨p, hp0, hp1, hp2⟩ := rat_dense_le hx0 hδ
      obtain ⟨q, hq0, hq1, hq2⟩ := rat_dense_le hy0 hδ
      have hap : (a : ℝ) ≤ p := by
        have : δ ≤ x - a := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have haq : (a : ℝ) ≤ q := by
        have : δ ≤ y - a := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hle_sup : F p q ≤ lowerRatExt F x y :=
        le_csSup hbdd ⟨p, q, hp0, hp2, hq0, hq2, rfl⟩
      have hdiff := hLip x hx y hy p (hQ p hp0) q (hQ q hq0)
        hax.le hxb hay.le hyb hap (le_trans hp2 hxb) haq (le_trans hq2 hyb)
      have hmax1 : max (x - p) 0 ≤ δ := max_le (by linarith) hδ.le
      have hmax2 : max (y - q) 0 ≤ δ := max_le (by linarith) hδ.le
      have hδ2 : δ ≤ η / (2 * (L + 1)) := min_le_right _ _
      have hLstep : L * (2 * δ) < η := by
        have h1 : L * (2 * δ) ≤ (L + 1) * (2 * δ) := by nlinarith
        have h2 : (L + 1) * (2 * δ) ≤ (L + 1) * (2 * (η / (2 * (L + 1)))) := by
          have : 0 ≤ L + 1 := by linarith
          nlinarith
        have h3 : (L + 1) * (2 * (η / (2 * (L + 1)))) = η := by
          have : L + 1 ≠ 0 := by linarith
          field_simp
        have h4 : L * (2 * δ) < (L + 1) * (2 * δ) := by nlinarith
        linarith
      have : F x y - F p q ≤ L * (2 * δ) := by nlinarith
      linarith
  · intro ⟨x0, y0⟩ hmem
    have hx0 : 0 < x0 := hmem.1
    have hy0 : 0 < y0 := hmem.2
    obtain ⟨a, ha0, ha_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min x0 y0 / 4 by positivity)
    have ha_q : (0 : ℚ) < a := by exact_mod_cast ha0
    have h2a_x : (2 * (a : ℝ)) < x0 := by linarith [ha_lt, min_le_left x0 y0]
    have h2a_y : (2 * (a : ℝ)) < y0 := by linarith [ha_lt, min_le_right x0 y0]
    obtain ⟨N, hN⟩ := exists_nat_gt (max x0 y0 + 1)
    let b : ℚ := (N : ℚ) + 1
    have hxb : x0 + 1 ≤ (b : ℝ) := by push_cast [b]; linarith [le_max_left x0 y0]
    have hyb : y0 + 1 ≤ (b : ℝ) := by push_cast [b]; linarith [le_max_right x0 y0]
    have hab : a < b := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ))
    obtain ⟨hL0, hLip⟩ := hLipD a b ha_q hab
    let L : ℝ := (F (b : ℝ) (b : ℝ) - F ((a / 2 : ℚ) : ℝ) ((a / 2 : ℚ) : ℝ)) / ((a / 2 : ℚ) : ℝ)
    have hbox_lip : ∀ x₁ y₁ x₂ y₂ : ℝ,
        2 * (a : ℝ) ≤ x₁ → x₁ ≤ (b : ℝ) → 2 * (a : ℝ) ≤ y₁ → y₁ ≤ (b : ℝ) →
        2 * (a : ℝ) ≤ x₂ → x₂ ≤ (b : ℝ) → 2 * (a : ℝ) ≤ y₂ → y₂ ≤ (b : ℝ) →
        lowerRatExt F x₁ y₁ - lowerRatExt F x₂ y₂ ≤ L * (|x₁ - x₂| + |y₁ - y₂|) := by
      intro x₁ y₁ x₂ y₂ hx1a hx1b hy1a hy1b hx2a hx2b hy2a hy2b
      have ha_r : (0 : ℝ) < a := by exact_mod_cast ha_q
      have hx1_pos : 0 < x₁ := by linarith
      have hy1_pos : 0 < y₁ := by linarith
      have hx2_pos : 0 < x₂ := by linarith
      have hy2_pos : 0 < y₂ := by linarith
      obtain ⟨hne1, _⟩ := hset_ne_bdd x₁ hx1_pos y₁ hy1_pos
      obtain ⟨_, hbdd2⟩ := hset_ne_bdd x₂ hx2_pos y₂ hy2_pos
      have hδ_le : ∀ δ : ℝ, 0 < δ → δ < a →
          lowerRatExt F x₁ y₁ ≤ lowerRatExt F x₂ y₂ + L * (|x₁ - x₂| + |y₁ - y₂| + 2 * δ) := by
        intro δ hδ hδa
        obtain ⟨p₂, hp2_0, hp2_lo, hp2_hi⟩ := rat_dense_le hx2_pos hδ
        obtain ⟨q₂, hq2_0, hq2_lo, hq2_hi⟩ := rat_dense_le hy2_pos hδ
        have hap2 : (a : ℝ) ≤ p₂ := by linarith
        have haq2 : (a : ℝ) ≤ q₂ := by linarith
        have hF2_le : F p₂ q₂ ≤ lowerRatExt F x₂ y₂ :=
          le_csSup hbdd2 ⟨p₂, q₂, hp2_0, hp2_hi, hq2_0, hq2_hi, rfl⟩
        refine csSup_le hne1 ?_
        rintro v ⟨p₁, q₁, hp1_0, hp1_hi, hq1_0, hq1_hi, rfl⟩
        let p1' : ℚ := max p₁ a
        let q1' : ℚ := max q₁ a
        have hp1'_0 : (0 : ℚ) < p1' := lt_of_lt_of_le ha_q (le_max_right _ _)
        have hq1'_0 : (0 : ℚ) < q1' := lt_of_lt_of_le ha_q (le_max_right _ _)
        have hp1'_le : (p1' : ℝ) ≤ x₁ := by
          dsimp only [p1']; rw [Rat.cast_max]; exact max_le hp1_hi (by linarith)
        have hq1'_le : (q1' : ℝ) ≤ y₁ := by
          dsimp only [q1']; rw [Rat.cast_max]; exact max_le hq1_hi (by linarith)
        have hmono_1 : F p₁ q₁ ≤ F p1' q1' :=
          hMono2 p₁ (hQ p₁ hp1_0) q₁ (hQ q₁ hq1_0) p1' (hQ p1' hp1'_0) q1' (hQ q1' hq1'_0)
            (by exact_mod_cast hp1_0) (by exact_mod_cast hq1_0)
            (by exact_mod_cast le_max_left p₁ a) (by exact_mod_cast le_max_left q₁ a)
        have hd := hLip p1' (hQ p1' hp1'_0) q1' (hQ q1' hq1'_0) p₂ (hQ p₂ hp2_0) q₂ (hQ q₂ hq2_0)
          (by exact_mod_cast le_max_right p₁ a) (le_trans hp1'_le hx1b)
          (by exact_mod_cast le_max_right q₁ a) (le_trans hq1'_le hy1b)
          hap2 (le_trans hp2_hi hx2b) haq2 (le_trans hq2_hi hy2b)
        have hmx : max ((p1' : ℝ) - p₂) 0 ≤ |x₁ - x₂| + δ := by
          refine max_le ?_ (by positivity)
          have : x₁ - x₂ ≤ |x₁ - x₂| := le_abs_self _
          linarith
        have hmy : max ((q1' : ℝ) - q₂) 0 ≤ |y₁ - y₂| + δ := by
          refine max_le ?_ (by positivity)
          have : y₁ - y₂ ≤ |y₁ - y₂| := le_abs_self _
          linarith
        nlinarith
      by_contra hgt
      push Not at hgt
      let gap : ℝ := lowerRatExt F x₁ y₁ - lowerRatExt F x₂ y₂ - L * (|x₁ - x₂| + |y₁ - y₂|)
      have hgap : 0 < gap := by dsimp only [gap]; linarith
      let δ : ℝ := min ((a : ℝ) / 2) (gap / (2 * (L + 1)))
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      have hδa : δ < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hstep := hδ_le δ hδ hδa
      have hL2 : L * (2 * δ) < gap := by
        have h1 : δ ≤ gap / (2 * (L + 1)) := min_le_right _ _
        have h2 : (L + 1) * (2 * (gap / (2 * (L + 1)))) = gap := by
          have : L + 1 ≠ 0 := by linarith
          field_simp
        nlinarith
      dsimp only [gap] at hL2
      linarith
    have hcontAt : ContinuousAt (fun p : ℝ × ℝ => lowerRatExt F p.1 p.2) (x0, y0) := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let r : ℝ := min (min (x0 - 2 * a) (y0 - 2 * a)) (min 1 (ε / (2 * (L + 1))))
      have hr : 0 < r :=
        lt_min (lt_min (by linarith) (by linarith)) (lt_min zero_lt_one (by positivity))
      refine ⟨r, hr, fun p hp => ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hp
      rw [Real.dist_eq, Real.dist_eq] at hp
      rw [Real.dist_eq]
      have hx1a : 2 * (a : ℝ) ≤ p.1 := by
        have : r ≤ x0 - 2 * a := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [(abs_lt.mp hp.1).1]
      have hx1b : p.1 ≤ (b : ℝ) := by
        have : r ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [(abs_lt.mp hp.1).2]
      have hy1a : 2 * (a : ℝ) ≤ p.2 := by
        have : r ≤ y0 - 2 * a := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith [(abs_lt.mp hp.2).1]
      have hy1b : p.2 ≤ (b : ℝ) := by
        have : r ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [(abs_lt.mp hp.2).2]
      have h1 := hbox_lip p.1 p.2 x0 y0 hx1a hx1b hy1a hy1b h2a_x.le (by linarith [hxb])
        h2a_y.le (by linarith [hyb])
      have h2 := hbox_lip x0 y0 p.1 p.2 h2a_x.le (by linarith [hxb]) h2a_y.le (by linarith [hyb])
        hx1a hx1b hy1a hy1b
      rw [abs_sub_comm x0 p.1, abs_sub_comm y0 p.2] at h2
      have hbound : L * (|p.1 - x0| + |p.2 - y0|) < ε := by
        have hr_eps : r ≤ ε / (2 * (L + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hsum : |p.1 - x0| + |p.2 - y0| < 2 * r := by linarith [hp.1, hp.2]
        have hL1 : 0 < L + 1 := by linarith [hL0]
        have hstep1 : L * (|p.1 - x0| + |p.2 - y0|) < (L + 1) * (2 * r) := by
          have hnn : 0 ≤ |p.1 - x0| + |p.2 - y0| := by positivity
          calc L * (|p.1 - x0| + |p.2 - y0|)
              ≤ (L + 1) * (|p.1 - x0| + |p.2 - y0|) :=
                mul_le_mul_of_nonneg_right (by linarith) hnn
            _ < (L + 1) * (2 * r) := mul_lt_mul_of_pos_left hsum hL1
        have hstep2 : (L + 1) * (2 * r) ≤ (L + 1) * (2 * (ε / (2 * (L + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hr_eps]) hL1.le
        have hmul : (L + 1) * (2 * (ε / (2 * (L + 1)))) = ε := by
          have : L + 1 ≠ 0 := hL1.ne'
          field_simp
        linarith [hstep1, hstep2, hmul]
      rw [abs_lt]
      exact ⟨by linarith [h2, hbound], by linarith [h1, hbound]⟩
    exact hcontAt.continuousWithinAt

/-- Nonnegative rational enumeration `ℕ → ℝ`. -/
@[expose] noncomputable def nnRatEnum (n : ℕ) : ℝ :=
  match Encodable.decode (α := ℚ) n with
  | some q => if 0 ≤ q then (q : ℝ) else 0
  | none => 0

lemma nnRatEnum_nonneg (n : ℕ) : 0 ≤ nnRatEnum n := by
  unfold nnRatEnum
  cases h : Encodable.decode (α := ℚ) n with
  | none => exact le_rfl
  | some q =>
    dsimp only
    split_ifs with hq
    · exact_mod_cast hq
    · exact le_rfl

lemma nnRatEnum_surj {q : ℚ} (hq : 0 ≤ q) :
    nnRatEnum (Encodable.encode q) = (q : ℝ) := by
  simp [nnRatEnum, Encodable.encodek, hq]

end

end Papers.arxiv_2507_04015
