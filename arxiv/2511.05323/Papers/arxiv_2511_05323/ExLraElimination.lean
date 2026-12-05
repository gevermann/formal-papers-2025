module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05323.ExLraSyntax
import Papers.arxiv_2511_05323.ExLraFourierMotzkin
import Papers.arxiv_2511_05323.LiraPrelims
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Size Ramsey Quantifier Elimination for Existential LRA

This module proves soundness and completeness of `elimRamseyExLRA` (`ExLraSyntax.lean`),
establishing linear-size Ramsey quantifier elimination for arbitrary **existential LRA** formulas
`∃ e ∈ ℝ^m, φ(x, y, e, z)` (`main.tex:141-144`, `main.tex:224-249`), directly handling non-strict
real inequalities and equalities without DNF or Fourier–Motzkin formula blowup.

The completeness proof combines:
1. Infinite Ramsey monochromatic thinning (`Cslib.infinite_graph_ramsey` via `Defs.lean`),
2. Uniform mixed strict/non-strict Fourier–Motzkin projection (`fm_exists_projection_mixed` in
   `ExLraFourierMotzkin.lean`, built on `CslibFrontier`'s `Matrix.FourierMotzkin.combination`)
   instantiated over both `ℝ` and `Lex5`, and
3. Finite-dimensional real subspace projection/section decomposition (`exists_field_proj_section`
   in `LiraPrelims.lean`).

## Main results

* `Papers.arxiv_2511_05323.ramseyExists_exLra_iff_elim`: Soundness and completeness of
  `elimRamseyExLRA` for every existential LRA formula `∃ e ∈ ℝ^m, φ(x, y, e, z)`.
-/

public section

namespace Papers.arxiv_2511_05323

open Filter Topology
open scoped Matrix

private theorem tendsto_finset_sum_real_ex {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem eventually_forall_mem_list_ex {α : Type*} (L : List α) (P : α → ℕ → Prop)
    (h : ∀ x ∈ L, ∀ᶠ n in atTop, P x n) :
    ∀ᶠ n in atTop, ∀ x ∈ L, P x n := by
  induction L with
  | nil => exact Eventually.of_forall fun _ _ hx => by simp at hx
  | cons a rest ih =>
    have ha := h a (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    filter_upwards [ha, hrest] with n hna hnrest x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hna
    · exact hnrest x hx

/-! ### Real-Coefficient Quantifier-Free LRA Cube Forward Theorem -/

/-- Pure real-coefficient limit decomposition using `exists_field_proj_section (K := ℝ)`. -/
private theorem real_limit_decomp {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (v : ℕ → Fin k → ℝ) (γ : Fin m → ℝ)
    (hlim : ∀ r : Fin m, Tendsto (fun n => ∑ j, M r j * v n j) atTop (𝓝 (γ r))) :
    ∃ (u : Fin k → ℝ) (p q : ℕ → Fin k → ℝ),
      (∀ r : Fin m, ∑ j, M r j * u j = γ r) ∧
      (∀ n j, v n j = u j + p n j + q n j) ∧
      (∀ n r, ∑ j, M r j * p n j = 0) ∧
      (∀ j : Fin k, Tendsto (fun n => q n j) atTop (𝓝 0)) := by
  classical
  obtain ⟨P, S, hPM, hMSP⟩ := exists_field_proj_section M
  have hM_S : ∀ w : Fin m → ℝ, M *ᵥ (S *ᵥ w) = w - P *ᵥ w := by
    intro w
    have h1 : M *ᵥ (S *ᵥ w) + P *ᵥ w = w := by
      rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hMSP, Matrix.one_mulVec]
    funext r
    have hr := congr_fun h1 r
    simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢
    linarith
  have hPγ : P *ᵥ γ = 0 := by
    funext r
    have hlimP : Tendsto (fun n => (P *ᵥ (M *ᵥ v n)) r) atTop (𝓝 ((P *ᵥ γ) r)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finset_sum_real_ex _ (fun s n => P r s * ∑ j, M s j * v n j)
        (fun s => P r s * γ s) fun s _ => (hlim s).const_mul (P r s)
    have hzero : ∀ n, (P *ᵥ (M *ᵥ v n)) r = 0 := fun n => by
      rw [Matrix.mulVec_mulVec, hPM, Matrix.zero_mulVec, Pi.zero_apply]
    have hlim0 : Tendsto (fun n => (P *ᵥ (M *ᵥ v n)) r) atTop (𝓝 0) := by
      simpa only [hzero] using tendsto_const_nhds
    exact tendsto_nhds_unique hlimP hlim0
  let u : Fin k → ℝ := S *ᵥ γ
  let q : ℕ → Fin k → ℝ := fun n => S *ᵥ (M *ᵥ v n - γ)
  let p : ℕ → Fin k → ℝ := fun n => (v n - u) - q n
  refine ⟨u, p, q, ?_, ?_, ?_, ?_⟩
  · intro r
    have hu : M *ᵥ u = γ := by
      dsimp only [u]
      rw [hM_S, hPγ, sub_zero]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hu r
  · intro n j
    simp only [p, Pi.sub_apply]
    ring
  · intro n r
    have hu : M *ᵥ u = γ := by
      dsimp only [u]
      rw [hM_S, hPγ, sub_zero]
    have hp : M *ᵥ p n = 0 := by
      dsimp only [p, q]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hu, hM_S]
      have hPq : P *ᵥ (M *ᵥ v n - γ) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPM, Matrix.zero_mulVec, hPγ, sub_zero]
      rw [hPq, sub_zero, sub_self]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hp r
  · intro j
    have hsum : Tendsto (fun n => ∑ r : Fin m, S j r * ((M *ᵥ v n) r - γ r))
        atTop (𝓝 (∑ r : Fin m, S j r * (γ r - γ r))) :=
      tendsto_finset_sum_real_ex _ (fun r n => S j r * ((M *ᵥ v n) r - γ r))
        (fun r => S j r * (γ r - γ r)) fun r _ =>
          ((hlim r).sub tendsto_const_nhds).const_mul (S j r)
    simpa only [q, Matrix.mulVec, dotProduct, Pi.sub_apply, sub_self, mul_zero,
      Finset.sum_const_zero] using hsum

/-- Quantifier-free real-coefficient cube forward theorem: an infinite clique for a finite system
of real linear inequalities `A x + B y + c ◁ 0` yields `(u, wInf, w0)` with `wInf ≠ 0 ∨ w0 ≠ 0`
satisfying the `Lex5` inequality for every row. -/
private theorem qf_real_cube_forward {r k : ℕ}
    (A B : Matrix (Fin r) (Fin k) ℝ) (c : Fin r → ℝ) (strict : Fin r → Bool)
    (v0 : ℕ → Fin k → ℝ) (hv0_inj : Function.Injective v0)
    (hv0_cl : ∀ i j, i < j → ∀ s : Fin r,
      MixedLe (strict s) ((∑ t, A s t * v0 i t) + (∑ t, B s t * v0 j t) + c s) 0) :
    ∃ u wInf w0 : Fin k → ℝ,
      (wInf ≠ 0 ∨ w0 ≠ 0) ∧
      ∀ s : Fin r,
        MixedLe (strict s)
          (⟨∑ t, B s t * wInf t,
            ∑ t, A s t * wInf t,
            (∑ t, A s t * u t) + (∑ t, B s t * u t) + c s,
            ∑ t, A s t * w0 t,
            ∑ t, B s t * w0 t⟩ : Lex5) 0 := by
  classical
  let evalA : Fin r → (Fin k → ℝ) → ℝ := fun s x => ∑ t, A s t * x t
  let evalB : Fin r → (Fin k → ℝ) → ℝ := fun s y => ∑ t, B s t * y t
  let v1 : ℕ → Fin k → ℝ := fun n => v0 (n + 1)
  have hB_bdd : ∀ g ∈ (List.finRange r).map (fun s n => evalB s (v1 n)),
      ∃ M : ℝ, ∀ n, g n ≤ M := by
    intro g hg
    simp only [List.mem_map, List.mem_finRange, true_and] at hg
    rcases hg with ⟨s, rfl⟩
    refine ⟨-evalA s (v0 0) - c s, fun n => ?_⟩
    have h := hv0_cl 0 (n + 1) (Nat.succ_pos n) s
    cases hs : strict s <;> simp only [hs, mixedLe_false, mixedLe_true] at h
    · linarith
    · linarith
  obtain ⟨σ₁, hσ₁, hB_lim⟩ := exists_strictMono_forall_tendsto _ hB_bdd
  let v2 : ℕ → Fin k → ℝ := v1 ∘ σ₁
  have hv2_inj : Function.Injective v2 :=
    (hv0_inj.comp (fun _ _ h => Nat.succ.inj h)).comp hσ₁.injective
  have hv2_cl : ∀ i j, i < j → ∀ s : Fin r,
      MixedLe (strict s) (evalA s (v2 i) + evalB s (v2 j) + c s) 0 :=
    fun i j hij s => hv0_cl _ _ (Nat.succ_lt_succ (hσ₁ hij)) s
  let bConvP : Fin r → Prop := fun s => ∃ β : ℝ, Tendsto (fun n => evalB s (v2 n)) atTop (𝓝 β)
  let R_bConv : List (Fin r) := (List.finRange r).filter (fun s => decide (bConvP s))
  have hA_bdd : ∀ g ∈ R_bConv.map (fun s n => evalA s (v2 n)), ∃ M : ℝ, ∀ n, g n ≤ M := by
    intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨s, hs, rfl⟩
    obtain ⟨β, hβ⟩ := of_decide_eq_true (List.mem_filter.mp hs).2
    refine ⟨-β - c s, fun n => ?_⟩
    have hlim_j : Tendsto (fun j => evalA s (v2 n) + evalB s (v2 j) + c s)
        atTop (𝓝 (evalA s (v2 n) + β + c s)) := (hβ.const_add _).add_const _
    have hle : evalA s (v2 n) + β + c s ≤ 0 := by
      refine le_of_tendsto hlim_j (eventually_atTop.mpr ⟨n + 1, fun j hj => ?_⟩)
      have h := hv2_cl n j (by omega) s
      cases hs' : strict s <;> simp only [hs', mixedLe_false, mixedLe_true] at h
      · exact h
      · exact le_of_lt h
    linarith
  obtain ⟨σ₂, hσ₂, hA_lim⟩ := exists_strictMono_forall_tendsto _ hA_bdd
  let v3 : ℕ → Fin k → ℝ := v2 ∘ σ₂
  have hv3_inj : Function.Injective v3 := hv2_inj.comp hσ₂.injective
  have hv3_cl : ∀ i j, i < j → ∀ s : Fin r,
      MixedLe (strict s) (evalA s (v3 i) + evalB s (v3 j) + c s) 0 :=
    fun i j hij s => hv2_cl _ _ (hσ₂ hij) s
  let aConvP : Fin r → Prop :=
    fun s => bConvP s ∧ ∃ α : ℝ, Tendsto (fun n => evalA s (v3 n)) atTop (𝓝 α)
  let R_aConv : List (Fin r) := (List.finRange r).filter (fun s => decide (aConvP s))
  let convB : List ((Fin k → ℝ) × ℝ) := R_bConv.map fun s => (B s,
    if h : ∃ β : ℝ, Tendsto (fun n => evalB s (v3 n)) atTop (𝓝 β) then
      Classical.choose h
    else 0)
  let convA : List ((Fin k → ℝ) × ℝ) := R_aConv.map fun s => (A s,
    if h : ∃ α : ℝ, Tendsto (fun n => evalA s (v3 n)) atTop (𝓝 α) then
      Classical.choose h
    else 0)
  let convList : List ((Fin k → ℝ) × ℝ) := convB ++ convA
  let m : ℕ := convList.length
  let M : Matrix (Fin m) (Fin k) ℝ := fun i => (convList.get i).1
  let γ : Fin m → ℝ := fun i => (convList.get i).2
  have hconv_lim : ∀ i : Fin m, Tendsto (fun n => ∑ j, M i j * v3 n j) atTop (𝓝 (γ i)) := by
    intro i
    have hmem : convList.get i ∈ convList := List.get_mem _ _
    simp only [convList, List.mem_append] at hmem
    rcases hmem with hB | hA
    · simp only [convB, List.mem_map] at hB
      rcases hB with ⟨s, hs, heq⟩
      obtain ⟨β, hβ⟩ := of_decide_eq_true (List.mem_filter.mp hs).2
      have hex : ∃ β', Tendsto (fun n => evalB s (v3 n)) atTop (𝓝 β') :=
        ⟨β, hβ.comp hσ₂.tendsto_atTop⟩
      have hM : M i = B s := by change ((convB ++ convA).get i).1 = _; rw [← heq]
      have hγ : γ i = Classical.choose hex := by
        change ((convB ++ convA).get i).2 = _; rw [← heq]; simp [hex]
      rw [hM, hγ]
      exact Classical.choose_spec hex
    · simp only [convA, List.mem_map] at hA
      rcases hA with ⟨s, hs, heq⟩
      have hex : ∃ α', Tendsto (fun n => evalA s (v3 n)) atTop (𝓝 α') :=
        (of_decide_eq_true (List.mem_filter.mp hs).2).2
      have hM : M i = A s := by change ((convB ++ convA).get i).1 = _; rw [← heq]
      have hγ : γ i = Classical.choose hex := by
        change ((convB ++ convA).get i).2 = _; rw [← heq]; simp [hex]
      rw [hM, hγ]
      exact Classical.choose_spec hex
  obtain ⟨u, p, q, hu_eq, hv_decomp, hp_ker, hq_zero⟩ := real_limit_decomp M v3 γ hconv_lim
  have hB_u_ker : ∀ s ∈ R_bConv,
      Tendsto (fun n => evalB s (v3 n)) atTop (𝓝 (evalB s u)) ∧ ∀ n, evalB s (p n) = 0 := by
    intro s hs
    obtain ⟨β, hβ⟩ := of_decide_eq_true (List.mem_filter.mp hs).2
    have hex : ∃ β', Tendsto (fun n => evalB s (v3 n)) atTop (𝓝 β') :=
      ⟨β, hβ.comp hσ₂.tendsto_atTop⟩
    let entry := (B s, if h : ∃ β', Tendsto (fun n => evalB s (v3 n)) atTop (𝓝 β')
      then Classical.choose h else 0)
    have hmem : entry ∈ convList := List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hM : M i = B s := by change (convList.get i).1 = _; rw [hi]
    have hγ : γ i = Classical.choose hex := by
      change (convList.get i).2 = _; rw [hi]; simp [entry, hex]
    have hu : evalB s u = Classical.choose hex := by
      have := hu_eq i; rw [hM, hγ] at this; exact this
    refine ⟨hu ▸ Classical.choose_spec hex, fun n => ?_⟩
    have := hp_ker n i; rw [hM] at this; exact this
  have hA_u_ker : ∀ s ∈ R_aConv,
      Tendsto (fun n => evalA s (v3 n)) atTop (𝓝 (evalA s u)) ∧ ∀ n, evalA s (p n) = 0 := by
    intro s hs
    have hex : ∃ α', Tendsto (fun n => evalA s (v3 n)) atTop (𝓝 α') :=
      (of_decide_eq_true (List.mem_filter.mp hs).2).2
    let entry := (A s, if h : ∃ α', Tendsto (fun n => evalA s (v3 n)) atTop (𝓝 α')
      then Classical.choose h else 0)
    have hmem : entry ∈ convList := List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hM : M i = A s := by change (convList.get i).1 = _; rw [hi]
    have hγ : γ i = Classical.choose hex := by
      change (convList.get i).2 = _; rw [hi]; simp [entry, hex]
    have hu : evalA s u = Classical.choose hex := by
      have := hu_eq i; rw [hM, hγ] at this; exact this
    refine ⟨hu ▸ Classical.choose_spec hex, fun n => ?_⟩
    have := hp_ker n i; rw [hM] at this; exact this
  have hq_lin : ∀ (row : Fin k → ℝ), Tendsto (fun n => ∑ t, row t * q n t) atTop (𝓝 0) := by
    intro row
    have := tendsto_finset_sum_real_ex (Finset.univ : Finset (Fin k))
      (fun t n => row t * q n t) (fun t => row t * 0)
      fun t _ => (hq_zero t).const_mul (row t)
    simpa only [mul_zero, Finset.sum_const_zero] using this
  have hB_bot : ∀ s : Fin r, s ∉ R_bConv → Tendsto (fun n => evalB s (p n)) atTop atBot := by
    intro s hnot
    have hnotP : ¬ bConvP s := fun h =>
      hnot (List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true h⟩)
    have hlim := hB_lim (fun n => evalB s (v1 n)) (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
    have hbot : Tendsto (fun n => evalB s (v3 n)) atTop atBot := by
      rcases hlim with hb | ⟨β, hβ⟩
      · exact hb.comp hσ₂.tendsto_atTop
      · exact absurd ⟨β, hβ⟩ hnotP
    have hsplit : ∀ n, evalB s (p n) = evalB s (v3 n) - evalB s u - evalB s (q n) := fun n => by
      have hpt : ∀ t, B s t * p n t = B s t * v3 n t - B s t * u t - B s t * q n t := fun t => by
        rw [hv_decomp n t]; ring
      simp only [evalB, hpt, Finset.sum_sub_distrib]
    simp only [hsplit]
    have := (hbot.atBot_add (tendsto_const_nhds (x := -evalB s u))).atBot_add (hq_lin (B s)).neg
    simpa only [sub_eq_add_neg] using this
  have hA_bot : ∀ s ∈ R_bConv, s ∉ R_aConv → Tendsto (fun n => evalA s (p n)) atTop atBot := by
    intro s hsB hnot
    have hbp : bConvP s := of_decide_eq_true (List.mem_filter.mp hsB).2
    have hnotA : ¬ ∃ α, Tendsto (fun n => evalA s (v3 n)) atTop (𝓝 α) := fun h =>
      hnot (List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true ⟨hbp, h⟩⟩)
    have hlim := hA_lim (fun n => evalA s (v2 n)) (List.mem_map.mpr ⟨s, hsB, rfl⟩)
    have hbot : Tendsto (fun n => evalA s (v3 n)) atTop atBot := by
      rcases hlim with ha | ⟨α, hα⟩
      · exact ha
      · exact absurd ⟨α, hα⟩ hnotA
    have hsplit : ∀ n, evalA s (p n) = evalA s (v3 n) - evalA s u - evalA s (q n) := fun n => by
      have hpt : ∀ t, A s t * p n t = A s t * v3 n t - A s t * u t - A s t * q n t := fun t => by
        rw [hv_decomp n t]; ring
      simp only [evalA, hpt, Finset.sum_sub_distrib]
    simp only [hsplit]
    have := (hbot.atBot_add (tendsto_const_nhds (x := -evalA s u))).atBot_add (hq_lin (A s)).neg
    simpa only [sub_eq_add_neg] using this
  have hEvNeg : ∀ᶠ n in atTop,
      (∀ s : Fin r, s ∉ R_bConv → evalB s (p n) < 0) ∧
      (∀ s ∈ R_bConv, s ∉ R_aConv → evalA s (p n) < 0) := by
    have h1 : ∀ᶠ n in atTop, ∀ s ∈ List.finRange r, s ∉ R_bConv → evalB s (p n) < 0 := by
      refine eventually_forall_mem_list_ex (List.finRange r) _ fun s _ => ?_
      by_cases h : s ∉ R_bConv
      · filter_upwards [(tendsto_atBot.mp (hB_bot s h)) (-1)] with n hn _; linarith
      · exact Eventually.of_forall fun _ hs => absurd hs h
    have h2 : ∀ᶠ n in atTop, ∀ s ∈ R_bConv, s ∉ R_aConv → evalA s (p n) < 0 := by
      refine eventually_forall_mem_list_ex R_bConv _ fun s hsB => ?_
      by_cases h : s ∉ R_aConv
      · filter_upwards [(tendsto_atBot.mp (hA_bot s hsB h)) (-1)] with n hn _; linarith
      · exact Eventually.of_forall fun _ hs => absurd hs h
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨fun s => hn1 s (List.mem_finRange s), hn2⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hEvNeg
  have hU_le : ∀ s ∈ R_aConv, evalA s u + evalB s u + c s ≤ 0 := by
    intro s hsA
    have hsB : s ∈ R_bConv := List.mem_filter.mpr
      ⟨List.mem_finRange s, decide_eq_true (of_decide_eq_true (List.mem_filter.mp hsA).2).1⟩
    have hBlim := (hB_u_ker s hsB).1
    have hAlim := (hA_u_ker s hsA).1
    have hstep_i : ∀ i, evalA s (v3 i) + evalB s u + c s ≤ 0 := by
      intro i
      refine le_of_tendsto ((hBlim.const_add _).add_const _)
        (eventually_atTop.mpr ⟨i + 1, fun j hj => ?_⟩)
      have h := hv3_cl i j (by omega) s
      cases hs' : strict s <;> simp only [hs', mixedLe_false, mixedLe_true] at h
      · exact h
      · exact le_of_lt h
    exact le_of_tendsto ((hAlim.add_const _).add_const _) (Eventually.of_forall hstep_i)
  have hTight_q : ∀ s ∈ R_aConv, evalA s u + evalB s u + c s = 0 →
      ∀ i j, i < j → MixedLe (strict s) (evalA s (q i) + evalB s (q j)) 0 := by
    intro s hsA htight i j hij
    have hsB : s ∈ R_bConv := List.mem_filter.mpr
      ⟨List.mem_finRange s, decide_eq_true (of_decide_eq_true (List.mem_filter.mp hsA).2).1⟩
    have hA0 := (hA_u_ker s hsA).2 i
    have hB0 := (hB_u_ker s hsB).2 j
    have hAi : evalA s (v3 i) = evalA s u + evalA s (q i) := by
      have hpt : ∀ t, A s t * v3 i t = A s t * u t + A s t * p i t + A s t * q i t := fun t => by
        rw [hv_decomp i t]; ring
      have : evalA s (v3 i) = evalA s u + evalA s (p i) + evalA s (q i) := by
        simp only [evalA, hpt, Finset.sum_add_distrib]
      rw [this, hA0, add_zero]
    have hBj : evalB s (v3 j) = evalB s u + evalB s (q j) := by
      have hpt : ∀ t, B s t * v3 j t = B s t * u t + B s t * p j t + B s t * q j t := fun t => by
        rw [hv_decomp j t]; ring
      have : evalB s (v3 j) = evalB s u + evalB s (p j) + evalB s (q j) := by
        simp only [evalB, hpt, Finset.sum_add_distrib]
      rw [this, hB0, add_zero]
    have hEq : evalA s (v3 i) + evalB s (v3 j) + c s = evalA s (q i) + evalB s (q j) := by
      rw [hAi, hBj]; linarith
    rw [← hEq]
    exact hv3_cl i j hij s
  have hFinish : ∀ (nInf : ℕ) (w0 : Fin k → ℝ),
      N₁ ≤ nInf → (p nInf ≠ 0 ∨ w0 ≠ 0) →
      (∀ s ∈ R_aConv, evalA s u + evalB s u + c s = 0 →
        if strict s then evalA s w0 < 0 ∨ (evalA s w0 = 0 ∧ evalB s w0 < 0)
        else evalA s w0 < 0 ∨ (evalA s w0 = 0 ∧ evalB s w0 ≤ 0)) →
      ∃ u' wInf w0' : Fin k → ℝ, (wInf ≠ 0 ∨ w0' ≠ 0) ∧
        ∀ s : Fin r,
          MixedLe (strict s)
            (⟨evalB s wInf, evalA s wInf, evalA s u' + evalB s u' + c s,
              evalA s w0', evalB s w0'⟩ : Lex5) 0 := by
    intro nInf w0 hnInf hnz hqW
    refine ⟨u, p nInf, w0, hnz, fun s => ?_⟩
    by_cases hsB : s ∈ R_bConv
    · have ht1 : evalB s (p nInf) = 0 := (hB_u_ker s hsB).2 nInf
      by_cases hsA : s ∈ R_aConv
      · have ht2 : evalA s (p nInf) = 0 := (hA_u_ker s hsA).2 nInf
        rcases lt_or_eq_of_le (hU_le s hsA) with ht3lt | ht3eq
        · cases hs' : strict s
          · simp only [mixedLe_false, lex5_le_zero_iff]
            exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inl ht3lt⟩⟩
          · simp only [mixedLe_true, lex5_lt_zero_iff]
            exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inl ht3lt⟩⟩
        · have hq := hqW s hsA ht3eq
          cases hs' : strict s <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hq
          · simp only [mixedLe_false, lex5_le_zero_iff]
            exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inr ⟨ht3eq, hq⟩⟩⟩
          · simp only [mixedLe_true, lex5_lt_zero_iff]
            exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inr ⟨ht3eq, hq⟩⟩⟩
      · have ht2lt : evalA s (p nInf) < 0 := (hN₁ nInf hnInf).2 s hsB hsA
        cases hs' : strict s
        · simp only [mixedLe_false, lex5_le_zero_iff]
          exact Or.inr ⟨ht1, Or.inl ht2lt⟩
        · simp only [mixedLe_true, lex5_lt_zero_iff]
          exact Or.inr ⟨ht1, Or.inl ht2lt⟩
    · have ht1lt : evalB s (p nInf) < 0 := (hN₁ nInf hnInf).1 s hsB
      cases hs' : strict s
      · simp only [mixedLe_false, lex5_le_zero_iff]
        exact Or.inl ht1lt
      · simp only [mixedLe_true, lex5_lt_zero_iff]
        exact Or.inl ht1lt
  let Zq : Set ℕ := {n | q n = 0}
  by_cases hZq : Zq.Infinite
  · obtain ⟨n₁, hn₁Z, hn₁ge⟩ : ∃ n₁ ∈ Zq, N₁ ≤ n₁ := by
      obtain ⟨n₁, hn₁⟩ := (hZq.sdiff (Set.finite_Iio N₁)).nonempty
      exact ⟨n₁, hn₁.1, not_lt.mp hn₁.2⟩
    obtain ⟨n₂, hn₂Z, hn₂gt⟩ : ∃ n₂ ∈ Zq, n₁ < n₂ := by
      obtain ⟨n₂, hn₂⟩ := (hZq.sdiff (Set.finite_Iic n₁)).nonempty
      exact ⟨n₂, hn₂.1, not_le.mp hn₂.2⟩
    have hchoose : ∃ nInf, N₁ ≤ nInf ∧ p nInf ≠ 0 := by
      by_cases h1 : p n₁ = 0
      · refine ⟨n₂, le_trans hn₁ge hn₂gt.le, fun h2 => ?_⟩
        have heq : v3 n₁ = v3 n₂ := funext fun t => by
          rw [hv_decomp n₁ t, hv_decomp n₂ t, congr_fun h1 t, congr_fun h2 t,
            congr_fun hn₁Z t, congr_fun hn₂Z t]
        have := hv3_inj heq
        omega
      · exact ⟨n₁, hn₁ge, h1⟩
    obtain ⟨nInf, hnInf, hnz⟩ := hchoose
    refine hFinish nInf 0 hnInf (Or.inl hnz) fun s hsA htight => ?_
    have hq0 := hTight_q s hsA htight n₁ n₂ hn₂gt
    rw [hn₁Z, hn₂Z] at hq0
    simp only [evalA, evalB, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hq0 ⊢
    cases hs' : strict s <;>
      simp only [hs', mixedLe_false, mixedLe_true, Bool.false_eq_true, ↓reduceIte] at hq0 ⊢
    · exact Or.inr ⟨trivial, le_rfl⟩
    · exact absurd hq0 (lt_irrefl 0)
  · have hfin : Zq.Finite := Set.not_infinite.mp hZq
    obtain ⟨N₂, hN₂⟩ : ∃ N₂, ∀ n ≥ N₂, q n ≠ 0 := by
      by_cases hne : hfin.toFinset.Nonempty
      · refine ⟨hfin.toFinset.max' hne + 1, fun n hn h0 => ?_⟩
        have := Finset.le_max' hfin.toFinset n (hfin.mem_toFinset.mpr h0)
        omega
      · refine ⟨0, fun n _ h0 => hne ⟨n, hfin.mem_toFinset.mpr h0⟩⟩
    let R_tight : List (Fin r) := R_aConv.filter (fun s => decide (evalA s u + evalB s u + c s = 0))
    have hAq_le : ∀ g ∈ R_tight.map (fun s n => evalA s (q (n + N₂))), ∀ n, g n ≤ 0 := by
      intro g hg n
      simp only [List.mem_map] at hg
      rcases hg with ⟨s, hs, rfl⟩
      simp only [R_tight, List.mem_filter, decide_eq_true_eq] at hs
      have hle : evalA s (q (n + N₂)) + 0 ≤ 0 := by
        refine le_of_tendsto ((hq_lin (B s)).const_add _)
          (eventually_atTop.mpr ⟨n + N₂ + 1, fun j hj => ?_⟩)
        have h := hTight_q s hs.1 hs.2 (n + N₂) j (by omega)
        cases hs' : strict s <;> simp only [hs', mixedLe_false, mixedLe_true] at h
        · exact h
        · exact le_of_lt h
      linarith
    obtain ⟨σ₃, hσ₃, hAq_sign⟩ := exists_strictMono_lt_or_eq_zero _ hAq_le
    let w0 : Fin k → ℝ := q (σ₃ 1 + N₂)
    have hw0_ne : w0 ≠ 0 := hN₂ (σ₃ 1 + N₂) (by omega)
    refine hFinish N₁ w0 le_rfl (Or.inr hw0_ne) fun s hsA htight => ?_
    have hsT : s ∈ R_tight := List.mem_filter.mpr ⟨hsA, decide_eq_true htight⟩
    rcases hAq_sign _ (List.mem_map.mpr ⟨s, hsT, rfl⟩) with heq0 | hlt0
    · have ha0 : evalA s (q (σ₃ 0 + N₂)) = 0 := heq0 0
      have ha1 : evalA s w0 = 0 := heq0 1
      have hq01 := hTight_q s hsA htight (σ₃ 0 + N₂) (σ₃ 1 + N₂)
        (Nat.add_lt_add_right (hσ₃ Nat.zero_lt_one) N₂)
      rw [ha0, zero_add] at hq01
      cases hs' : strict s <;>
        simp only [hs', mixedLe_false, mixedLe_true, Bool.false_eq_true, ↓reduceIte] at hq01 ⊢
      · exact Or.inr ⟨ha1, hq01⟩
      · exact Or.inr ⟨ha1, hq01⟩
    · have ha1 : evalA s w0 < 0 := hlt0 1
      cases strict s <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Or.inl ha1
      · exact Or.inl ha1

/-! ### Existential LRA Cube Forward & Backward Theorems -/

private def expandExLraIneqs {k m p : ℕ} :
    List (ExLraAtom k m p) → List (ExLraLinForm k m p × Bool)
  | [] => []
  | .le f :: rest => (f, false) :: expandExLraIneqs rest
  | .lt f :: rest => (f, true) :: expandExLraIneqs rest
  | .eq f :: rest => (f, false) :: (f.neg, false) :: expandExLraIneqs rest

private theorem expandExLraIneqs_holds {k m p : ℕ} (S : List (ExLraAtom k m p))
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ)
    (hS : ∀ a ∈ S, a.eval x y e z) :
    ∀ q ∈ expandExLraIneqs S, MixedLe q.2 (q.1.evalDiff x y e z) 0 := by
  induction S with
  | nil => intro _ hq; simp [expandExLraIneqs] at hq
  | cons a rest ih =>
    have hrest := ih (fun b hb => hS b (by simp [hb]))
    have ha := hS a (by simp)
    cases a with
    | le f =>
      intro q hq
      simp only [expandExLraIneqs, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simpa [mixedLe_false] using ha
      · exact hrest q hq
    | lt f =>
      intro q hq
      simp only [expandExLraIneqs, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simpa [mixedLe_true] using ha
      · exact hrest q hq
    | eq f =>
      intro q hq
      simp only [expandExLraIneqs, List.mem_cons] at hq
      simp only [ExLraAtom.eval_eq] at ha
      rcases hq with rfl | rfl | hq
      · simp only [mixedLe_false]; exact le_of_eq ha
      · simp only [mixedLe_false, ExLraLinForm.evalDiff_neg]; linarith
      · exact hrest q hq

private theorem mem_expandExLraIneqs {k m p : ℕ} (S : List (ExLraAtom k m p))
    {a : ExLraAtom k m p} (ha : a ∈ S) :
    match a with
    | .le f => (f, false) ∈ expandExLraIneqs S
    | .lt f => (f, true) ∈ expandExLraIneqs S
    | .eq f => (f, false) ∈ expandExLraIneqs S ∧ (f.neg, false) ∈ expandExLraIneqs S := by
  induction S with
  | nil => simp at ha
  | cons b rest ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hrest
    · cases a <;> simp [expandExLraIneqs]
    · have hprev := ih hrest
      cases b <;> cases a <;> simp only [expandExLraIneqs, List.mem_cons] at hprev ⊢ <;> tauto

/-- **Existential LRA Cube Forward Theorem**:
eliminates inner existential variables via uniform mixed Fourier–Motzkin (`ℝ` → `Lex5`) and
extracts `(u, wInf, w0, eInf2, eInf1, eU, e01, e02)`. -/
private theorem exLra_cube_forward {k m p : ℕ} (S : List (ExLraAtom k m p)) (z : Fin p → ℝ)
    (hRam : RamseyExists (fun x y => ∃ e : Fin m → ℝ, ∀ a ∈ S, a.eval x y e z)) :
    ∃ (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ),
      (wInf ≠ 0 ∨ w0 ≠ 0) ∧
      ∀ a ∈ S, a.elim.eval (packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z) := by
  classical
  obtain ⟨v, hv_inj, hv_cl⟩ := ramseyExists_iff.mp hRam
  let L := expandExLraIneqs S
  let r := L.length
  let C : Matrix (Fin r) (Fin m) ℝ := fun i l => (L.get i).1.g l
  let A : Matrix (Fin r) (Fin k) ℝ := fun i t => (L.get i).1.a t
  let B : Matrix (Fin r) (Fin k) ℝ := fun i t => (L.get i).1.b t
  let c : Fin r → ℝ := fun i => (∑ s, (L.get i).1.c s * z s) - (L.get i).1.rhs
  let strict : Fin r → Bool := fun i => (L.get i).2
  obtain ⟨r', T, strict', hFM⟩ := fm_exists_projection_mixed C strict
  have hProjCl : ∀ i j, i < j → ∀ s : Fin r',
      MixedLe (strict' s)
        ((∑ t, (T * A) s t * v i t) + (∑ t, (T * B) s t * v j t) + (T *ᵥ c) s) 0 := by
    intro i j hij
    obtain ⟨e, he⟩ := hv_cl i j hij
    have hR : ∃ e' : Fin m → ℝ, ∀ idx : Fin r,
        MixedLe (strict idx)
          ((∑ l, C idx l • e' l) +
            ((∑ t, A idx t * v i t) + (∑ t, B idx t * v j t) + c idx)) 0 := by
      refine ⟨e, fun idx => ?_⟩
      have h := expandExLraIneqs_holds S (v i) (v j) e z he (L.get idx) (List.get_mem _ _)
      have hEq : (L.get idx).1.evalDiff (v i) (v j) e z =
          (∑ l, C idx l • e l) + ((∑ t, A idx t * v i t) + (∑ t, B idx t * v j t) + c idx) := by
        simp only [ExLraLinForm.evalDiff_eq, C, A, B, c, smul_eq_mul]
        ring
      rwa [← hEq]
    have hT := (hFM ℝ (fun idx =>
      (∑ t, A idx t * v i t) + (∑ t, B idx t * v j t) + c idx)).mp hR
    intro s
    have hs := hT s
    have hEq : (∑ idx : Fin r, T s idx •
          ((∑ t, A idx t * v i t) + (∑ t, B idx t * v j t) + c idx)) =
        (∑ t, (T * A) s t * v i t) + (∑ t, (T * B) s t * v j t) + (T *ᵥ c) s := by
      simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul]
      congr 1
      · congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rwa [← hEq]
  obtain ⟨u, wInf, w0, hdir, hLexProj⟩ :=
    qf_real_cube_forward (T * A) (T * B) (T *ᵥ c) strict' v hv_inj hProjCl
  let rhsLex : Fin r → Lex5 := fun idx =>
    ⟨∑ t, B idx t * wInf t,
     ∑ t, A idx t * wInf t,
     (∑ t, A idx t * u t) + (∑ t, B idx t * u t) + c idx,
     ∑ t, A idx t * w0 t,
     ∑ t, B idx t * w0 t⟩
  have hLexT : ∀ s : Fin r', MixedLe (strict' s) (∑ idx : Fin r, T s idx • rhsLex idx) 0 := by
    intro s
    have hs := hLexProj s
    have hEq : (∑ idx : Fin r, T s idx • rhsLex idx) =
        ⟨∑ t, (T * B) s t * wInf t,
         ∑ t, (T * A) s t * wInf t,
         (∑ t, (T * A) s t * u t) + (∑ t, (T * B) s t * u t) + (T *ᵥ c) s,
         ∑ t, (T * A) s t * w0 t,
         ∑ t, (T * B) s t * w0 t⟩ := by
      apply Lex5.ext
      · simp only [Lex5.sum_x1, Lex5.smul_x1, rhsLex, Finset.mul_sum, Matrix.mul_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · simp only [Lex5.sum_x2, Lex5.smul_x2, rhsLex, Finset.mul_sum, Matrix.mul_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · simp only [Lex5.sum_x3, Lex5.smul_x3, rhsLex, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        congr 1
        · congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · simp only [Lex5.sum_x4, Lex5.smul_x4, rhsLex, Finset.mul_sum, Matrix.mul_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · simp only [Lex5.sum_x5, Lex5.smul_x5, rhsLex, Finset.mul_sum, Matrix.mul_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rwa [hEq]
  obtain ⟨eLex, heLex⟩ := (hFM Lex5 rhsLex).mpr hLexT
  let eInf2 : Fin m → ℝ := fun l => (eLex l).x1
  let eInf1 : Fin m → ℝ := fun l => (eLex l).x2
  let eU : Fin m → ℝ := fun l => (eLex l).x3
  let e01 : Fin m → ℝ := fun l => (eLex l).x4
  let e02 : Fin m → ℝ := fun l => (eLex l).x5
  refine ⟨u, wInf, w0, eInf2, eInf1, eU, e01, e02, hdir, ?_⟩
  have hRowVal : ∀ idx : Fin r,
      (∑ l : Fin m, C idx l • eLex l) + rhsLex idx =
        ⟨(∑ t, (L.get idx).1.b t * wInf t) + (∑ l, (L.get idx).1.g l * eInf2 l),
         (∑ t, (L.get idx).1.a t * wInf t) + (∑ l, (L.get idx).1.g l * eInf1 l),
         (L.get idx).1.evalDiff u u eU z,
         (∑ t, (L.get idx).1.a t * w0 t) + (∑ l, (L.get idx).1.g l * e01 l),
         (∑ t, (L.get idx).1.b t * w0 t) + (∑ l, (L.get idx).1.g l * e02 l)⟩ := by
    intro idx
    apply Lex5.ext
    · simp only [Lex5.add_x1, Lex5.sum_x1, Lex5.smul_x1, C, B, rhsLex, eInf2]; ring
    · simp only [Lex5.add_x2, Lex5.sum_x2, Lex5.smul_x2, C, A, rhsLex, eInf1]; ring
    · simp only [Lex5.add_x3, Lex5.sum_x3, Lex5.smul_x3, ExLraLinForm.evalDiff_eq,
        C, A, B, c, rhsLex, eU]; ring
    · simp only [Lex5.add_x4, Lex5.sum_x4, Lex5.smul_x4, C, A, rhsLex, e01]; ring
    · simp only [Lex5.add_x5, Lex5.sum_x5, Lex5.smul_x5, C, B, rhsLex, e02]; ring
  intro a ha
  cases a with
  | lt f =>
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (mem_expandExLraIneqs S ha)
    have h := heLex idx
    rw [hRowVal idx] at h
    have hst : strict idx = true := by change (L.get idx).2 = _; rw [hidx]
    have hf : (L.get idx).1 = f := by rw [hidx]
    rw [hst, hf] at h
    simp only [mixedLe_true, lex5_lt_zero_iff] at h
    simpa only [ExLraAtom.elim_lt, eval_realLex5Lt, ExLraLinForm.sum_c1, ExLraLinForm.sum_c2,
      ExLraLinForm.sum_c3, ExLraLinForm.sum_c4, ExLraLinForm.sum_c5] using h
  | le f =>
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (mem_expandExLraIneqs S ha)
    have h := heLex idx
    rw [hRowVal idx] at h
    have hst : strict idx = false := by change (L.get idx).2 = _; rw [hidx]
    have hf : (L.get idx).1 = f := by rw [hidx]
    rw [hst, hf] at h
    simp only [mixedLe_false, lex5_le_zero_iff] at h
    simpa only [ExLraAtom.elim_le, eval_realLex5Le, ExLraLinForm.sum_c1, ExLraLinForm.sum_c2,
      ExLraLinForm.sum_c3, ExLraLinForm.sum_c4, ExLraLinForm.sum_c5] using h
  | eq f =>
    obtain ⟨hm1, hm2⟩ := mem_expandExLraIneqs S ha
    obtain ⟨idx1, hidx1⟩ := List.mem_iff_get.mp hm1
    obtain ⟨idx2, hidx2⟩ := List.mem_iff_get.mp hm2
    have h1 := heLex idx1
    have h2 := heLex idx2
    rw [hRowVal idx1] at h1
    rw [hRowVal idx2] at h2
    have hst1 : strict idx1 = false := by change (L.get idx1).2 = _; rw [hidx1]
    have hst2 : strict idx2 = false := by change (L.get idx2).2 = _; rw [hidx2]
    have hf1 : (L.get idx1).1 = f := by rw [hidx1]
    have hf2 : (L.get idx2).1 = f.neg := by rw [hidx2]
    rw [hst1, hf1] at h1
    rw [hst2, hf2] at h2
    simp only [mixedLe_false, lex5_le_zero_iff, ExLraLinForm.neg_a,
      ExLraLinForm.neg_b, ExLraLinForm.neg_g, neg_mul, Finset.sum_neg_distrib,
      ExLraLinForm.evalDiff_neg] at h1 h2
    simp only [ExLraAtom.elim_eq, eval_realLex5Eq, ExLraLinForm.sum_c1, ExLraLinForm.sum_c2,
      ExLraLinForm.sum_c3, ExLraLinForm.sum_c4, ExLraLinForm.sum_c5]
    rcases h1 with a1 | ⟨a1, a2 | ⟨a2, a3 | ⟨a3, a4 | ⟨a4, a5⟩⟩⟩⟩ <;>
      rcases h2 with b1 | ⟨b1, b2 | ⟨b2, b3 | ⟨b3, b4 | ⟨b4, b5⟩⟩⟩⟩ <;>
      first
      | linarith
      | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def iterNatEx (init : ℕ) (step : ℕ → ℕ) : ℕ → ℕ
  | 0 => init
  | n + 1 => step (iterNatEx init step n)

/-- **Existential LRA Cube Backward Theorem**:
constructs `v n = u + λₙ • wInf + εₙ • w0` and 5-term affine existential witnesses
`e_{i,j} = eU + λᵢ • eInf1 + λⱼ • eInf2 + εᵢ • e01 + εⱼ • e02` satisfying every atom in `S`. -/
private theorem exLra_cube_backward {k m p : ℕ} (S : List (ExLraAtom k m p))
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ)
    (hdir : wInf ≠ 0 ∨ w0 ≠ 0)
    (helim : ∀ a ∈ S, a.elim.eval (packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z)) :
    RamseyExists (fun x y => ∃ e : Fin m → ℝ, ∀ a ∈ S, a.eval x y e z) := by
  classical
  let t1 : ExLraLinForm k m p → ℝ := fun f => (∑ i, f.b i * wInf i) + (∑ l, f.g l * eInf2 l)
  let t2 : ExLraLinForm k m p → ℝ := fun f => (∑ i, f.a i * wInf i) + (∑ l, f.g l * eInf1 l)
  let t3 : ExLraLinForm k m p → ℝ := fun f => f.evalDiff u u eU z
  let t4 : ExLraLinForm k m p → ℝ := fun f => (∑ i, f.a i * w0 i) + (∑ l, f.g l * e01 l)
  let t5 : ExLraLinForm k m p → ℝ := fun f => (∑ i, f.b i * w0 i) + (∑ l, f.g l * e02 l)
  let linForms : List (ExLraLinForm k m p) := S.map fun a =>
    match a with | .lt f => f | .le f => f | .eq f => f
  have hExpand : ∀ (f : ExLraLinForm k m p) (li lj : ℕ) (ei ej : ℝ),
      f.evalDiff
        (fun i => u i + (li : ℝ) * wInf i + ei * w0 i)
        (fun i => u i + (lj : ℝ) * wInf i + ej * w0 i)
        (fun l => eU l + (li : ℝ) * eInf1 l + (lj : ℝ) * eInf2 l + ei * e01 l + ej * e02 l) z =
        (lj : ℝ) * t1 f + (li : ℝ) * t2 f + t3 f + ei * t4 f + ej * t5 f := by
    intro f li lj ei ej
    simp only [ExLraLinForm.evalDiff_eq, t1, t2, t3, t4, t5, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    have h1 : ∀ {n : ℕ} (c w : Fin n → ℝ) (s : ℝ),
        ∑ i, c i * (s * w i) = ∑ i, s * (c i * w i) :=
      fun c w s => Finset.sum_congr rfl fun i _ => by ring
    rw [h1 f.a wInf, h1 f.a w0, h1 f.b wInf, h1 f.b w0,
      h1 f.g eInf1, h1 f.g eInf2, h1 f.g e01, h1 f.g e02]
    ring
  let sumRho : ℝ := (linForms.map fun f =>
    if t4 f < 0 then (|t5 f| + 1) / (-t4 f) else 0).sum
  have hsumRho_nn : 0 ≤ sumRho := List.sum_nonneg fun x hx => by
    simp only [List.mem_map] at hx; rcases hx with ⟨f, _, rfl⟩
    split_ifs with h
    · have : 0 < -t4 f := by linarith
      positivity
    · exact le_rfl
  let denomRho : ℝ := 2 + sumRho
  have hdenomRho_pos : 0 < denomRho := by dsimp only [denomRho]; linarith
  let ρ : ℝ := 1 / denomRho
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_one : ρ < 1 := by rw [div_lt_one hdenomRho_pos]; dsimp only [denomRho]; linarith
  have hρ_bound : ∀ f ∈ linForms, t4 f < 0 → ρ * |t5 f| < -t4 f := by
    intro f hf ht4
    have hpos : 0 < -t4 f := by linarith
    have hle : (|t5 f| + 1) / (-t4 f) ≤ sumRho :=
      List.single_le_sum (fun x hx => by
        simp only [List.mem_map] at hx; rcases hx with ⟨g, _, rfl⟩
        split_ifs with hg
        · have : 0 < -t4 g := by linarith
          positivity
        · exact le_rfl) _ (List.mem_map.mpr ⟨f, hf, by simp [ht4]⟩)
    have hden : (|t5 f| + 1) / (-t4 f) < denomRho := by dsimp only [denomRho]; linarith
    have hmul := (div_lt_iff₀ hpos).mp hden
    dsimp only [ρ]; rw [one_div, inv_mul_lt_iff₀ hdenomRho_pos]; linarith
  let sumEps : ℝ := (linForms.map fun f =>
    if t3 f < 0 then (|t4 f| + |t5 f| + 1) / (-t3 f) else 0).sum
  have hsumEps_nn : 0 ≤ sumEps := List.sum_nonneg fun x hx => by
    simp only [List.mem_map] at hx; rcases hx with ⟨f, _, rfl⟩
    split_ifs with h
    · have : 0 < -t3 f := by linarith
      positivity
    · exact le_rfl
  let denomEps : ℝ := 2 + sumEps
  have hdenomEps_pos : 0 < denomEps := by dsimp only [denomEps]; linarith
  let ε₀ : ℝ := 1 / denomEps
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le_one : ε₀ ≤ 1 := by rw [div_le_one hdenomEps_pos]; dsimp only [denomEps]; linarith
  have hε₀_bound : ∀ f ∈ linForms, t3 f < 0 → ε₀ * (|t4 f| + |t5 f|) < -t3 f := by
    intro f hf ht3
    have hpos : 0 < -t3 f := by linarith
    have hle : (|t4 f| + |t5 f| + 1) / (-t3 f) ≤ sumEps :=
      List.single_le_sum (fun x hx => by
        simp only [List.mem_map] at hx; rcases hx with ⟨g, _, rfl⟩
        split_ifs with hg
        · have : 0 < -t3 g := by linarith
          positivity
        · exact le_rfl) _ (List.mem_map.mpr ⟨f, hf, by simp [ht3]⟩)
    have hden : (|t4 f| + |t5 f| + 1) / (-t3 f) < denomEps := by dsimp only [denomEps]; linarith
    have hmul := (div_lt_iff₀ hpos).mp hden
    dsimp only [ε₀]; rw [one_div, inv_mul_lt_iff₀ hdenomEps_pos]; linarith
  let eps : ℕ → ℝ := fun n => ε₀ * ρ ^ n
  have heps_pos : ∀ n, 0 < eps n := fun n => by positivity
  have heps_le : ∀ n, eps n ≤ ε₀ := fun n => by
    simpa [eps] using mul_le_mul_of_nonneg_left (pow_le_one₀ hρ_pos.le hρ_lt_one.le) hε₀_pos.le
  have heps_strictAnti : StrictAnti eps := fun i j hij =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hρ_pos hρ_lt_one hij) hε₀_pos
  let lam0 : ℕ := 1 + (linForms.map fun f =>
    if t2 f < 0 then Nat.ceil ((|t3 f| + |t4 f| + |t5 f| + 1) / (-t2 f)) else 0).sum
  have hlam0_bound : ∀ f ∈ linForms, t2 f < 0 →
      |t3 f| + |t4 f| + |t5 f| < (lam0 : ℝ) * (-t2 f) := by
    intro f hf ht2
    have hpos : 0 < -t2 f := by linarith
    have hleNat : Nat.ceil ((|t3 f| + |t4 f| + |t5 f| + 1) / (-t2 f)) ≤ lam0 :=
      le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.mpr ⟨f, hf, by simp [ht2]⟩)) (Nat.le_add_left _ _)
    have hceil := le_trans (Nat.le_ceil _)
      (show (Nat.ceil _ : ℝ) ≤ (lam0 : ℝ) by exact_mod_cast hleNat)
    have hmul := (div_le_iff₀ hpos).mp hceil
    linarith
  let gapSum : ℕ := ∑ j : Fin k,
    if wInf j ≠ 0 then Nat.ceil ((2 * |w0 j| + 1) / |wInf j|) else 0
  let gap : ℕ := 1 + gapSum
  have hgap_pos : 0 < gap := by dsimp only [gap]; omega
  have hgap_bound : ∀ j : Fin k, wInf j ≠ 0 → 2 * |w0 j| < (gap : ℝ) * |wInf j| := by
    intro j hj
    have hpos : 0 < |wInf j| := abs_pos.mpr hj
    have h1 : (if wInf j ≠ 0 then Nat.ceil ((2 * |w0 j| + 1) / |wInf j|) else 0) ≤ gapSum :=
      Finset.single_le_sum (f := fun r : Fin k =>
        if wInf r ≠ 0 then Nat.ceil ((2 * |w0 r| + 1) / |wInf r|) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte] at h1
    have hleNat : Nat.ceil ((2 * |w0 j| + 1) / |wInf j|) ≤ gap := le_trans h1 (Nat.le_add_left _ _)
    have hceil := le_trans (Nat.le_ceil _)
      (show (Nat.ceil _ : ℝ) ≤ (gap : ℝ) by exact_mod_cast hleNat)
    have hmul := (div_le_iff₀ hpos).mp hceil
    linarith
  let nextLam : ℕ → ℕ := fun prev =>
    prev + gap + (linForms.map fun f =>
      if t1 f < 0 then
        Nat.ceil (((prev : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| + 1) / (-t1 f))
      else 0).sum
  let lam : ℕ → ℕ := iterNatEx lam0 nextLam
  have hlam_zero : lam 0 = lam0 := rfl
  have hlam_succ : ∀ n, lam (n + 1) = nextLam (lam n) := fun _ => rfl
  have hlam_step : ∀ n, lam n + gap ≤ lam (n + 1) := fun n => by
    rw [hlam_succ]; exact Nat.le_add_right _ _
  have hlam_strictMono : StrictMono lam := strictMono_nat_of_lt_succ fun n => by
    have := hlam_step n; omega
  have hlam_ge0 : ∀ n, lam0 ≤ lam n := fun n => by
    rw [← hlam_zero]; exact hlam_strictMono.monotone (Nat.zero_le n)
  have hlam_bound : ∀ n, ∀ f ∈ linForms, t1 f < 0 →
      (lam n : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| < (lam (n + 1) : ℝ) * (-t1 f) := by
    intro n f hf ht1
    have hpos : 0 < -t1 f := by linarith
    have hmem :
        Nat.ceil (((lam n : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| + 1) / (-t1 f)) ∈
          linForms.map (fun g =>
            if t1 g < 0 then
              Nat.ceil (((lam n : ℝ) * max 0 (t2 g) + |t3 g| + |t4 g| + |t5 g| + 1) / (-t1 g))
            else 0) :=
      List.mem_map.mpr ⟨f, hf, by simp [ht1]⟩
    have hleNat :
        Nat.ceil (((lam n : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| + 1) / (-t1 f)) ≤
          lam (n + 1) := by
      have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
      rw [hlam_succ]; dsimp only [nextLam]; omega
    have hceil := le_trans (Nat.le_ceil _) (show (Nat.ceil _ : ℝ) ≤ (lam (n + 1) : ℝ) by
      exact_mod_cast hleNat)
    have hmul := (div_le_iff₀ hpos).mp hceil
    linarith
  let v : ℕ → Fin k → ℝ := fun n i => u i + (lam n : ℝ) * wInf i + eps n * w0 i
  rw [ramseyExists_iff]
  refine ⟨v, ?_, ?_⟩
  · intro i j hv
    by_contra hne
    have hlt_imp : ∀ a b, a < b → v a = v b → False := by
      intro a b hlt hvab
      by_cases hR : wInf ≠ 0
      · obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hR
        have hcoord : u idx + (lam a : ℝ) * wInf idx + eps a * w0 idx =
            u idx + (lam b : ℝ) * wInf idx + eps b * w0 idx := congr_fun hvab idx
        have h1 : ((lam b : ℝ) - (lam a : ℝ)) * wInf idx = (eps a - eps b) * w0 idx := by linarith
        have hlamDiff : (gap : ℝ) ≤ (lam b : ℝ) - (lam a : ℝ) := by
          have hstep : lam a + gap ≤ lam b :=
            le_trans (hlam_step a) (hlam_strictMono.monotone (Nat.succ_le_of_lt hlt))
          have hstepR : (lam a : ℝ) + (gap : ℝ) ≤ (lam b : ℝ) := by exact_mod_cast hstep
          linarith
        have hlhs : 2 * |w0 idx| < |((lam b : ℝ) - (lam a : ℝ)) * wInf idx| := by
          rw [abs_mul, abs_of_nonneg (a := (lam b : ℝ) - (lam a : ℝ))
            (by linarith [show (0 : ℝ) < (gap : ℝ) by positivity])]
          exact lt_of_lt_of_le (hgap_bound idx hidx)
            (mul_le_mul_of_nonneg_right hlamDiff (abs_nonneg _))
        have hrhs : |(eps a - eps b) * w0 idx| ≤ 2 * |w0 idx| := by
          rw [abs_mul]
          have : |eps a - eps b| ≤ 2 := by
            have := heps_pos a; have := heps_pos b
            have := le_trans (heps_le a) hε₀_le_one; have := le_trans (heps_le b) hε₀_le_one
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        rw [h1] at hlhs; linarith
      · push Not at hR
        have h0 : w0 ≠ 0 := hdir.resolve_left (not_not.mpr hR)
        obtain ⟨idx, hidx⟩ := Function.ne_iff.mp h0
        have hcoord : u idx + (lam a : ℝ) * wInf idx + eps a * w0 idx =
            u idx + (lam b : ℝ) * wInf idx + eps b * w0 idx := congr_fun hvab idx
        rw [hR, Pi.zero_apply, mul_zero, mul_zero] at hcoord
        have heq : eps a = eps b := mul_right_cancel₀ hidx (by linarith)
        exact absurd heq (ne_of_gt (heps_strictAnti hlt))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_imp i j hlt hv
    · exact hlt_imp j i hlt hv.symm
  · intro i j hij
    let eij : Fin m → ℝ := fun l =>
      eU l + (lam i : ℝ) * eInf1 l + (lam j : ℝ) * eInf2 l + eps i * e01 l + eps j * e02 l
    refine ⟨eij, fun a ha => ?_⟩
    have hElim := helim a ha
    have hLexLt : ∀ f ∈ linForms,
        (t1 f < 0 ∨ (t1 f = 0 ∧ (t2 f < 0 ∨ (t2 f = 0 ∧ (t3 f < 0 ∨
          (t3 f = 0 ∧ (t4 f < 0 ∨ (t4 f = 0 ∧ t5 f < 0)))))))) →
        f.evalDiff (v i) (v j) eij z < 0 := by
      intro f hf hlex
      rw [hExpand f (lam i) (lam j) (eps i) (eps j)]
      rcases hlex with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩
      · have hjm : j = (j - 1) + 1 := by omega
        have hli : (lam i : ℝ) ≤ (lam (j - 1) : ℝ) := by
          exact_mod_cast hlam_strictMono.monotone (show i ≤ j - 1 by omega)
        have hB := hlam_bound (j - 1) f hf h1; rw [← hjm] at hB
        have hterm2 : (lam i : ℝ) * t2 f ≤ (lam (j - 1) : ℝ) * max 0 (t2 f) :=
          le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right hli (le_max_left _ _))
        have hterm3 : t3 f ≤ |t3 f| := le_abs_self _
        have hterm4 : eps i * t4 f ≤ |t4 f| := by
          have hle1 : eps i * |t4 f| ≤ 1 * |t4 f| :=
            mul_le_mul_of_nonneg_right (le_trans (heps_le i) hε₀_le_one) (abs_nonneg _)
          have hle2 : eps i * t4 f ≤ eps i * |t4 f| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos i).le
          linarith
        have hterm5 : eps j * t5 f ≤ |t5 f| := by
          have hle1 : eps j * |t5 f| ≤ 1 * |t5 f| :=
            mul_le_mul_of_nonneg_right (le_trans (heps_le j) hε₀_le_one) (abs_nonneg _)
          have hle2 : eps j * t5 f ≤ eps j * |t5 f| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le
          linarith
        linarith
      · rw [h1, mul_zero, zero_add]
        have hli : (lam0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hlam_ge0 i
        have hB := hlam0_bound f hf h2
        have hterm2 := mul_le_mul_of_nonneg_right hli (show 0 ≤ -t2 f by linarith)
        have hterm3 : t3 f ≤ |t3 f| := le_abs_self _
        have hterm4 : eps i * t4 f ≤ |t4 f| := by
          have hle1 : eps i * |t4 f| ≤ 1 * |t4 f| :=
            mul_le_mul_of_nonneg_right (le_trans (heps_le i) hε₀_le_one) (abs_nonneg _)
          have hle2 : eps i * t4 f ≤ eps i * |t4 f| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos i).le
          linarith
        have hterm5 : eps j * t5 f ≤ |t5 f| := by
          have hle1 : eps j * |t5 f| ≤ 1 * |t5 f| :=
            mul_le_mul_of_nonneg_right (le_trans (heps_le j) hε₀_le_one) (abs_nonneg _)
          have hle2 : eps j * t5 f ≤ eps j * |t5 f| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le
          linarith
        linarith
      · rw [h1, h2, mul_zero, mul_zero, add_zero, zero_add]
        have hB := hε₀_bound f hf h3
        have hterm4 : eps i * t4 f ≤ ε₀ * |t4 f| :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos i).le)
            (mul_le_mul_of_nonneg_right (heps_le i) (abs_nonneg _))
        have hterm5 : eps j * t5 f ≤ ε₀ * |t5 f| :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le)
            (mul_le_mul_of_nonneg_right (heps_le j) (abs_nonneg _))
        linarith
      · rw [h1, h2, h3, mul_zero, mul_zero, add_zero, add_zero, zero_add]
        have hB := hρ_bound f hf h4
        have hepsj : eps j ≤ eps i * ρ := by
          have hpow : ρ ^ j ≤ ρ ^ (i + 1) := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
            rw [pow_add]
            have hd : ρ ^ d ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt_one.le
            simpa using mul_le_mul_of_nonneg_left hd (pow_nonneg hρ_pos.le (i + 1))
          calc
            eps j = ε₀ * ρ ^ j := rfl
            _ ≤ ε₀ * ρ ^ (i + 1) := mul_le_mul_of_nonneg_left hpow hε₀_pos.le
            _ = eps i * ρ := by simp [eps, pow_succ, mul_assoc]
        have hterm5 : eps j * t5 f ≤ eps i * (ρ * |t5 f|) := by
          rw [← mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le)
            (mul_le_mul_of_nonneg_right hepsj (abs_nonneg _))
        have hstrict := mul_lt_mul_of_pos_left hB (heps_pos i)
        linarith
      · rw [h1, h2, h3, h4, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, zero_add]
        exact mul_neg_of_pos_of_neg (heps_pos j) h5
    cases a with
    | lt f =>
      simp only [ExLraAtom.elim_lt, eval_realLex5Lt, ExLraLinForm.sum_c1, ExLraLinForm.sum_c2,
        ExLraLinForm.sum_c3, ExLraLinForm.sum_c4, ExLraLinForm.sum_c5] at hElim
      simp only [ExLraAtom.eval_lt]
      exact hLexLt f (List.mem_map.mpr ⟨.lt f, ha, rfl⟩) hElim
    | le f =>
      simp only [ExLraAtom.elim_le, eval_realLex5Le, ExLraLinForm.sum_c1, ExLraLinForm.sum_c2,
        ExLraLinForm.sum_c3, ExLraLinForm.sum_c4, ExLraLinForm.sum_c5] at hElim
      have hf : f ∈ linForms := List.mem_map.mpr ⟨.le f, ha, rfl⟩
      simp only [ExLraAtom.eval_le]
      rcases hElim with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩
      · exact le_of_lt (hLexLt f hf (Or.inl h1))
      · exact le_of_lt (hLexLt f hf (Or.inr ⟨h1, Or.inl h2⟩))
      · exact le_of_lt (hLexLt f hf (Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩))
      · exact le_of_lt (hLexLt f hf (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inl h4⟩⟩⟩))
      · rw [hExpand f (lam i) (lam j) (eps i) (eps j)]
        dsimp only [t1, t2, t3, t4, t5]
        rw [h1, h2, h3, h4, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (heps_pos j).le h5
    | eq f =>
      simp only [ExLraAtom.elim_eq, eval_realLex5Eq, ExLraLinForm.sum_c1, ExLraLinForm.sum_c2,
        ExLraLinForm.sum_c3, ExLraLinForm.sum_c4, ExLraLinForm.sum_c5] at hElim
      rcases hElim with ⟨h1, h2, h3, h4, h5⟩
      simp only [ExLraAtom.eval_eq]
      rw [hExpand f (lam i) (lam j) (eps i) (eps j)]
      dsimp only [t1, t2, t3, t4, t5]
      rw [h1, h2, h3, h4, h5]
      ring

/-! ### Main Existential LRA Ramsey Quantifier Elimination Theorem -/

/-- **Ramsey Quantifier Elimination for Existential LRA (`main.tex:141-144, 224-249`)**:
For every existential LRA formula `∃ e ∈ ℝ^m, φ(x, y, e, z)` (with arbitrary Boolean combinations
of `<`, `≤`, `=`), `∃^ram x, y : ∃ e, φ(x, y, e, z)` holds iff the linear-size existential LRA
formula `elimRamseyExLRA φ` is satisfied at `z`. -/
theorem ramseyExists_exLra_iff_elim {k m p : ℕ} (φ : ExLraFormula k m p) (z : Fin p → ℝ) :
    RamseyExists (fun x y => φ.evalExists x y z) ↔ evalElimRamseyExLRA φ z := by
  classical
  have hnnf : RamseyExists (fun x y => φ.evalExists x y z) ↔
      RamseyExists (fun x y => ∃ e : Fin m → ℝ, φ.toNNF.evalMatrix x y e z) := by
    simp only [ramseyExists_iff, ExLraFormula.evalExists_iff, φ.toNNF_eval_iff]
  rw [hnnf, evalElimRamseyExLRA_iff]
  let nnf := φ.toNNF
  let atoms := nnf.atoms
  constructor
  · intro hram
    obtain ⟨a, ha, hcl⟩ := ramseyExists_iff.mp hram
    let eWit : ℕ → ℕ → (Fin m → ℝ) := fun i j =>
      if h : i < j then Classical.choose (hcl i j h) else 0
    have heWit : ∀ i j, (h : i < j) → nnf.evalMatrix (a i) (a j) (eWit i j) z := fun i j h => by
      dsimp only [eWit]; simp only [h, ↓reduceDIte]; exact Classical.choose_spec (hcl i j h)
    let col : ℕ → ℕ → (Fin atoms.length → Bool) := fun i j idx =>
      decide ((atoms.get idx).eval (a i) (a j) (eWit i j) z)
    obtain ⟨profile, σ, hσ, hmono⟩ := exists_monochromatic_strictMono col
    let S : List (ExLraAtom k m p) :=
      (List.finRange atoms.length).filterMap fun idx =>
        if profile idx then some (atoms.get idx) else none
    have hS_cl : RamseyExists (fun x y => ∃ e : Fin m → ℝ, ∀ b ∈ S, b.eval x y e z) := by
      rw [ramseyExists_iff]
      refine ⟨a ∘ σ, ha.comp hσ.injective, fun i j hij => ⟨eWit (σ i) (σ j), fun b hb => ?_⟩⟩
      simp only [S, List.mem_filterMap, List.mem_finRange, true_and] at hb
      rcases hb with ⟨idx, hidx⟩
      split_ifs at hidx with hprof
      injection hidx with heq
      rw [← heq]
      have hcol := congr_fun (hmono i j hij) idx
      simp only [col, hprof, decide_eq_true_eq] at hcol
      exact hcol
    obtain ⟨u, wInf, w0, eInf2, eInf1, eU, e01, e02, hdir, helim⟩ :=
      exLra_cube_forward S z hS_cl
    refine ⟨u, wInf, w0, eInf2, eInf1, eU, e01, e02, hdir, ?_⟩
    rw [nnf.eval_elimBody_iff_evalRel]
    have h01 := heWit (σ 0) (σ 1) (hσ Nat.zero_lt_one)
    rw [nnf.evalMatrix_eq_evalRel] at h01
    refine nnf.evalRel_mono (fun b hb htrue => ?_) h01
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hb
    have hprof : profile idx = true := by
      have hcol := congr_fun (hmono 0 1 Nat.zero_lt_one) idx
      by_cases hp : profile idx
      · exact hp
      · simp only [col, hp, decide_eq_false_iff_not] at hcol
        exact absurd htrue hcol
    exact helim _ (List.mem_filterMap.mpr ⟨idx, List.mem_finRange idx, by simp [hprof, atoms]⟩)
  · rintro ⟨u, wInf, w0, eInf2, eInf1, eU, e01, e02, hdir, hbody⟩
    let v := packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z
    let S : List (ExLraAtom k m p) := atoms.filter (fun b => decide (b.elim.eval v))
    have hS_elim : ∀ b ∈ S, b.elim.eval v :=
      fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2
    have hRamS := exLra_cube_backward S u wInf w0 eInf2 eInf1 eU e01 e02 z hdir hS_elim
    rw [nnf.eval_elimBody_iff_evalRel] at hbody
    refine hRamS.mono fun x y ⟨e, he⟩ => ⟨e, ?_⟩
    rw [nnf.evalMatrix_eq_evalRel]
    exact nnf.evalRel_mono (fun b hb hbe =>
      he b (List.mem_filter.mpr ⟨hb, decide_eq_true hbe⟩)) hbody

end Papers.arxiv_2511_05323
