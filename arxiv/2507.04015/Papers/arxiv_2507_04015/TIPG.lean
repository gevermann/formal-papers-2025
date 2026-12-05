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

public import Papers.arxiv_2507_04015.TIPGConcavity
public import Papers.arxiv_2507_04015.TIPGDual

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Existence of Unbalanced Time-Independent Point Games (TIPGs)

Combines finite-grid EBM duality (`TIPGDual.lean`) with anti-diagonal concavity
(`TIPGConcavity.lean`) to prove Mochon's dual existence theorem `exists_tipg` directly for every
bias `z ∈ (0, 1)` and tolerance `ε > 0`.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators
open Set Filter Topology

/-! ### Main Theorem: Unbalanced TIPG Existence -/

public section

/-- **Mochon's Unbalanced TIPG Existence Theorem**: for every bias `z ∈ (0, 1)` and tolerance
`ε > 0`, there exists a finite nonnegative grid `G ⊂ [0, ∞)` containing `0, 1, z + ε, 1 - z + ε`
and horizontal/vertical EBM functions `H, V : ℝ → ℝ → ℝ` on `G × G` satisfying
`H + V = δ_{(z + ε, 1 - z + ε)} - (1 - z) δ_{(0, 1)} - z δ_{(1, 0)}` on `G × G`. -/
theorem exists_tipg {z ε : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hε : 0 < ε) :
    ∃ (G : Finset ℝ), (∀ x ∈ G, 0 ≤ x) ∧ (0 : ℝ) ∈ G ∧ (1 : ℝ) ∈ G ∧
      z + ε ∈ G ∧ 1 - z + ε ∈ G ∧
      ∃ (H V : ℝ → ℝ → ℝ),
        (∀ y ∈ G, IsEBM G (fun x => H x y)) ∧
        (∀ x ∈ G, IsEBM G (fun y => V x y)) ∧
        ∀ x ∈ G, ∀ y ∈ G,
          H x y + V x y =
            (if x = z + ε ∧ y = 1 - z + ε then (1 : ℝ) else 0) -
            (if x = 0 ∧ y = 1 then 1 - z else 0) -
            (if x = 1 ∧ y = 0 then z else 0) := by
  classical
  let α : ℝ := z + ε
  let β : ℝ := 1 - z + ε
  let M : ℝ := max 2 (α + 1)
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMα : α + 1 ≤ M := le_max_right _ _
  have h1mz : 0 < 1 - z := sub_pos.mpr hz1
  let basePts : Fin 9 → ℝ := ![0, 1, 2, z, 1 - z, α, β, (1 - z) / 2, M]
  have hbase_nonneg : ∀ i : Fin 9, 0 ≤ basePts i := by
    intro i; fin_cases i <;> dsimp [basePts] <;> linarith
  let S0 : Finset ℝ := Finset.univ.image basePts
  have hmemS0 : ∀ i : Fin 9, basePts i ∈ S0 :=
    fun i => Finset.mem_image_of_mem basePts (Finset.mem_univ i)
  let Gn : ℕ → Finset ℝ := fun n => S0 ∪ (Finset.range (n + 1)).image nnRatEnum
  have hGn_nonneg : ∀ n, ∀ x ∈ Gn n, 0 ≤ x := by
    intro n x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact hbase_nonneg i
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2; exact nnRatEnum_nonneg k
  have hGn_mono : ∀ {m n}, m ≤ n → Gn m ⊆ Gn n := by
    intro m n hmn x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_union_left _ h1
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem nnRatEnum (Finset.mem_range.mpr (by omega)))
  have hbase_in : ∀ n (i : Fin 9), basePts i ∈ Gn n :=
    fun n i => Finset.mem_union_left _ (hmemS0 i)
  have h0_in : ∀ n, (0 : ℝ) ∈ Gn n := fun n => hbase_in n 0
  have h1_in : ∀ n, (1 : ℝ) ∈ Gn n := fun n => hbase_in n 1
  have h2_in : ∀ n, (2 : ℝ) ∈ Gn n := fun n => hbase_in n 2
  have hz_in : ∀ n, z ∈ Gn n := fun n => hbase_in n 3
  have h1mz_in : ∀ n, 1 - z ∈ Gn n := fun n => hbase_in n 4
  have hα_in : ∀ n, α ∈ Gn n := fun n => hbase_in n 5
  have hβ_in : ∀ n, β ∈ Gn n := fun n => hbase_in n 6
  have hhalf_in : ∀ n, (1 - z) / 2 ∈ Gn n := fun n => hbase_in n 7
  have hM_in : ∀ n, M ∈ Gn n := fun n => hbase_in n 8
  have hrat_in : ∀ (q : ℚ), 0 ≤ q → ∀ n ≥ Encodable.encode q, (q : ℝ) ∈ Gn n := by
    intro q hq n hn
    refine Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Encodable.encode q, ?_, nnRatEnum_surj hq⟩)
    exact Finset.mem_range.mpr (by omega)
  -- Target vector on each grid `Gn n`
  let tgt : ∀ n, ↥(Gn n) × ↥(Gn n) → ℝ := fun n p =>
    (if p.1.1 = α ∧ p.2.1 = β then (1 : ℝ) else 0) -
    (if p.1.1 = 0 ∧ p.2.1 = 1 then 1 - z else 0) -
    (if p.1.1 = 1 ∧ p.2.1 = 0 then z else 0)
  -- If `tgt n ∈ sumCone (Gn n)` for some `n`, we are immediately done!
  by_cases hsol : ∃ n : ℕ, tgt n ∈ sumCone (Gn n)
  · obtain ⟨n, H', hH', V', hV', hsum'⟩ := hsol
    refine ⟨Gn n, hGn_nonneg n, h0_in n, h1_in n, hα_in n, hβ_in n,
      fun x y => if hx : x ∈ Gn n then if hy : y ∈ Gn n then H' (⟨x, hx⟩, ⟨y, hy⟩) else 0 else 0,
      fun x y => if hx : x ∈ Gn n then if hy : y ∈ Gn n then V' (⟨x, hx⟩, ⟨y, hy⟩) else 0 else 0,
      ?_, ?_, ?_⟩
    · intro y hy
      refine ⟨?_, ?_⟩
      · have := (hH' ⟨y, hy⟩).1
        rw [← Finset.sum_coe_sort (Gn n)]
        simpa [hy] using this
      · intro lam hlam
        have := (hH' ⟨y, hy⟩).2 lam hlam
        rw [← Finset.sum_coe_sort (Gn n)]
        simpa [hy] using this
    · intro x hx
      refine ⟨?_, ?_⟩
      · have := (hV' ⟨x, hx⟩).1
        rw [← Finset.sum_coe_sort (Gn n)]
        simpa [hx] using this
      · intro lam hlam
        have := (hV' ⟨x, hx⟩).2 lam hlam
        rw [← Finset.sum_coe_sort (Gn n)]
        simpa [hx] using this
    · intro x hx y hy
      have hpt := congr_fun hsum' (⟨x, hx⟩, ⟨y, hy⟩)
      simpa [hx, hy, tgt, α, β] using hpt.symm
  -- Otherwise, derive a contradiction by normalizing separating functionals & passing to a limit.
  exfalso
  push Not at hsol
  have hsep_ex : ∀ n : ℕ, ∃ Fn : ℝ → ℝ → ℝ,
      (∀ y ∈ Gn n, IsDualEBM (Gn n) (fun x => Fn x y)) ∧
      (∀ x ∈ Gn n, IsDualEBM (Gn n) (fun y => Fn x y)) ∧
      (1 - z) * Fn 0 1 + z * Fn 1 0 = 0 ∧
      Fn 1 1 = 1 ∧
      Fn α β < 0 := by
    intro n
    obtain ⟨F0, hRow0, hCol0, hneg0⟩ := farkas_sumCone (hGn_nonneg n) (hsol n)
    have hpair_eq : ∑ p : ↥(Gn n) × ↥(Gn n), F0 p.1.1 p.2.1 * tgt n p =
        F0 α β - (1 - z) * F0 0 1 - z * F0 1 0 := by
      have h1 : ∀ p : ↥(Gn n) × ↥(Gn n),
          F0 p.1.1 p.2.1 * tgt n p =
            (if p = (⟨α, hα_in n⟩, ⟨β, hβ_in n⟩) then F0 α β else 0) -
            (if p = (⟨0, h0_in n⟩, ⟨1, h1_in n⟩) then (1 - z) * F0 0 1 else 0) -
            (if p = (⟨1, h1_in n⟩, ⟨0, h0_in n⟩) then z * F0 1 0 else 0) := by
        intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        dsimp only [tgt]
        have heq1 : ((⟨x, hx⟩, ⟨y, hy⟩) : ↥(Gn n) × ↥(Gn n)) =
            (⟨α, hα_in n⟩, ⟨β, hβ_in n⟩) ↔ x = α ∧ y = β := by
          simp [Prod.mk.injEq, Subtype.mk.injEq]
        have heq2 : ((⟨x, hx⟩, ⟨y, hy⟩) : ↥(Gn n) × ↥(Gn n)) =
            (⟨0, h0_in n⟩, ⟨1, h1_in n⟩) ↔ x = 0 ∧ y = 1 := by
          simp [Prod.mk.injEq, Subtype.mk.injEq]
        have heq3 : ((⟨x, hx⟩, ⟨y, hy⟩) : ↥(Gn n) × ↥(Gn n)) =
            (⟨1, h1_in n⟩, ⟨0, h0_in n⟩) ↔ x = 1 ∧ y = 0 := by
          simp [Prod.mk.injEq, Subtype.mk.injEq]
        simp only [heq1, heq2, heq3]
        have ht1 : F0 x y * (if x = α ∧ y = β then (1 : ℝ) else 0) =
            if x = α ∧ y = β then F0 α β else 0 := by
          split_ifs with h <;> [rw [h.1, h.2, mul_one]; rw [mul_zero]]
        have ht2 : F0 x y * (if x = 0 ∧ y = 1 then 1 - z else 0) =
            if x = 0 ∧ y = 1 then (1 - z) * F0 0 1 else 0 := by
          split_ifs with h <;> [rw [h.1, h.2, mul_comm]; rw [mul_zero]]
        have ht3 : F0 x y * (if x = 1 ∧ y = 0 then z else 0) =
            if x = 1 ∧ y = 0 then z * F0 1 0 else 0 := by
          split_ifs with h <;> [rw [h.1, h.2, mul_comm]; rw [mul_zero]]
        rw [mul_sub, mul_sub, ht1, ht2, ht3]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hpair_eq] at hneg0
    have hsep0 : F0 α β < (1 - z) * F0 0 1 + z * F0 1 0 := by linarith
    have hgap : (1 - z) * F0 0 1 + z * F0 1 0 < F0 1 1 :=
      dual_strict_gap (hGn_nonneg n) (h0_in n) (h1_in n) (h2_in n) hz0 hz1
        (hα_in n) (hβ_in n) hβ0 hRow0 hCol0 hsep0
    let c0 : ℝ := (1 - z) * F0 0 1 + z * F0 1 0
    let sc : ℝ := F0 1 1 - c0
    have hsc : 0 < sc := sub_pos.mpr hgap
    let Fn : ℝ → ℝ → ℝ := fun x y => (F0 x y - c0) / sc
    refine ⟨Fn, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy f hf
      have hrew : ∑ x ∈ Gn n, f x * Fn x y =
          (∑ x ∈ Gn n, f x * F0 x y - c0 * ∑ x ∈ Gn n, f x) / sc := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp only [Fn]; ring
      rw [hrew, hf.1, mul_zero, sub_zero]
      exact div_nonneg (hRow0 y hy f hf) hsc.le
    · intro x hx f hf
      have hrew : ∑ y ∈ Gn n, f y * Fn x y =
          (∑ y ∈ Gn n, f y * F0 x y - c0 * ∑ y ∈ Gn n, f y) / sc := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        dsimp only [Fn]; ring
      rw [hrew, hf.1, mul_zero, sub_zero]
      exact div_nonneg (hCol0 x hx f hf) hsc.le
    · dsimp only [Fn, c0, sc]; field_simp; ring
    · dsimp only [Fn, c0, sc]; exact div_self hsc.ne'
    · dsimp only [Fn]; exact div_neg_of_neg_of_pos (by dsimp only [c0]; linarith) hsc
  choose Fn hFn_row hFn_col hFn_norm0 hFn_norm1 hFn_neg using hsep_ex
  -- Enumerate all points of `D = ⋃ n, Gn n` and pairs in `D × D`
  let dEnum : ℕ → ℝ := fun k =>
    if hk : k < 9 then basePts ⟨k, hk⟩ else nnRatEnum (k - 9)
  let D : Set ℝ := Set.range dEnum
  have hD_eq : ∀ x : ℝ, x ∈ D ↔ ∃ n, x ∈ Gn n := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k < 9
      · exact ⟨0, by simpa [dEnum, hk] using hbase_in 0 ⟨k, hk⟩⟩
      · refine ⟨k - 9, Finset.mem_union_right _ ?_⟩
        simpa [dEnum, hk] using Finset.mem_image_of_mem nnRatEnum
          (Finset.mem_range.mpr (Nat.lt_succ_self (k - 9)))
    · rintro ⟨n, hx⟩
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨i.1, by simp [dEnum, i.2]⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨k + 9, by simp [dEnum]⟩
  have hD_mem_of_Gn : ∀ {n x}, x ∈ Gn n → x ∈ D := fun hx => (hD_eq _).mpr ⟨_, hx⟩
  have hQ_in_D : ∀ q : ℚ, 0 < q → (q : ℝ) ∈ D := fun q hq =>
    (hD_eq _).mpr ⟨Encodable.encode q, hrat_in q hq.le _ le_rfl⟩
  let pairEnum : ℕ → ℝ × ℝ := fun m => (dEnum (Nat.unpair m).1, dEnum (Nat.unpair m).2)
  let Bseq : ℕ → ℝ := fun m => unifBound z (pairEnum m).1 (pairEnum m).2
  let seq : ℕ → (ℕ → ℝ) := fun n m =>
    if (pairEnum m).1 = 0 ∧ (pairEnum m).2 = 0 then 0
    else if (pairEnum m).1 ∈ Gn n ∧ (pairEnum m).2 ∈ Gn n then
      Fn n (pairEnum m).1 (pairEnum m).2
    else 0
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.pi Set.univ (fun m => Icc (-(Bseq m)) (Bseq m)) := by
    intro n m _
    have hB0 : 0 ≤ Bseq m := unifBound_nonneg z _ _
    dsimp only [seq]
    split_ifs with h00 hmem
    · exact ⟨by linarith, hB0⟩
    · have hbd := normalized_dual_unifBound (hGn_nonneg n) (h0_in n) (h1_in n) (h2_in n)
        hz0 hz1 (hFn_row n) (hFn_col n) (hFn_norm0 n) (hFn_norm1 n)
        (pairEnum m).1 hmem.1 (pairEnum m).2 hmem.2 h00
      exact abs_le.mp hbd
    · exact ⟨by linarith, hB0⟩
  have hcomp : IsCompact (Set.pi Set.univ (fun m : ℕ => Icc (-(Bseq m)) (Bseq m))) :=
    isCompact_univ_pi (fun m => isCompact_Icc)
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hseq_mem
  have hcoord_lim : ∀ m : ℕ, Tendsto (fun k => seq (φ k) m) atTop (𝓝 (L m)) :=
    fun m => (continuous_apply m).continuousAt.tendsto.comp hφ_lim
  let F : ℝ → ℝ → ℝ := fun x y =>
    if h : ∃ m : ℕ, pairEnum m = (x, y) then L (Classical.choose h) else 0
  have hF_lim : ∀ x ∈ D, ∀ y ∈ D, ¬(x = 0 ∧ y = 0) →
      Tendsto (fun k => Fn (φ k) x y) atTop (𝓝 (F x y)) := by
    intro x hx y hy hne
    obtain ⟨kx, rfl⟩ := hx
    obtain ⟨ky, rfl⟩ := hy
    have hex : ∃ m : ℕ, pairEnum m = (dEnum kx, dEnum ky) :=
      ⟨Nat.pair kx ky, by simp [pairEnum, Nat.unpair_pair]⟩
    let m0 := Classical.choose hex
    have hm0 : pairEnum m0 = (dEnum kx, dEnum ky) := Classical.choose_spec hex
    have hF_eq : F (dEnum kx) (dEnum ky) = L m0 := by simp [F, hex, m0]
    rw [hF_eq]
    obtain ⟨nx, hnx⟩ := (hD_eq (dEnum kx)).mp ⟨kx, rfl⟩
    obtain ⟨ny, hny⟩ := (hD_eq (dEnum ky)).mp ⟨ky, rfl⟩
    let N0 := max nx ny
    refine (hcoord_lim m0).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N0] with k hk
    have hφk : N0 ≤ φ k := le_trans hk (hφ_mono.id_le k)
    have h1 : dEnum kx ∈ Gn (φ k) := hGn_mono (le_trans (le_max_left nx ny) hφk) hnx
    have h2 : dEnum ky ∈ Gn (φ k) := hGn_mono (le_trans (le_max_right nx ny) hφk) hny
    simp [seq, hm0, hne, h1, h2]
  -- Transfer finite-grid EBM duality to `F` on any finite `S ⊆ D` avoiding `(0, 0)`
  have hF_dualX : ∀ y ∈ D, ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ D) →
      (y = 0 → (0 : ℝ) ∉ S) → IsDualEBM S (fun x => F x y) := by
    intro y hy S hSD hno0 f hf
    obtain ⟨ny, hny⟩ := (hD_eq y).mp hy
    have hexN : ∃ N : ℕ, y ∈ Gn N ∧ S ⊆ Gn N := by
      have hS_ex : ∀ x : ↥S, ∃ nx, (x : ℝ) ∈ Gn nx := fun x => (hD_eq x.1).mp (hSD x.1 x.2)
      choose nx hnx using hS_ex
      let N := max ny (Finset.univ.sup nx)
      refine ⟨N, hGn_mono (le_max_left _ _) hny, fun x hx => ?_⟩
      exact hGn_mono (le_trans (Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : ↥S)))
        (le_max_right _ _)) (hnx ⟨x, hx⟩)
    obtain ⟨N, hyN, hSN⟩ := hexN
    have hsum_lim : Tendsto (fun k => ∑ x ∈ S, f x * Fn (φ k) x y) atTop
        (𝓝 (∑ x ∈ S, f x * F x y)) := by
      refine tendsto_finset_sum_real S (fun x hx => ?_)
      have hne : ¬(x = 0 ∧ y = 0) := by
        rintro ⟨rfl, rfl⟩; exact hno0 rfl hx
      exact (hF_lim x (hSD x hx) y hy hne).const_mul (f x)
    refine ge_of_tendsto hsum_lim ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hNφ : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
    have hSφ : S ⊆ Gn (φ k) := Finset.Subset.trans hSN (hGn_mono hNφ)
    have hyφ : y ∈ Gn (φ k) := hGn_mono hNφ hyN
    let f' : ℝ → ℝ := fun x => if x ∈ S then f x else 0
    have hf'_ebm : IsEBM (Gn (φ k)) f' := by
      refine ⟨?_, ?_⟩
      · rw [← Finset.sum_subset hSφ (fun x _ hx => by simp [f', hx])]
        simpa [f'] using hf.1
      · intro lam hlam
        rw [← Finset.sum_subset hSφ (fun x _ hx => by simp [f', hx])]
        have hcon : ∑ x ∈ S, f' x / (x + lam) = ∑ x ∈ S, f x / (x + lam) :=
          Finset.sum_congr rfl (fun x hx => by simp [f', hx])
        rw [hcon]; exact hf.2 lam hlam
    have hge := hFn_row (φ k) y hyφ f' hf'_ebm
    rw [← Finset.sum_subset hSφ (fun x _ hx => by simp [f', hx])] at hge
    simpa [f'] using hge
  have hF_dualY : ∀ x ∈ D, ∀ S : Finset ℝ, (∀ y ∈ S, y ∈ D) →
      (x = 0 → (0 : ℝ) ∉ S) → IsDualEBM S (fun y => F x y) := by
    intro x hx S hSD hno0 f hf
    obtain ⟨nx, hnx⟩ := (hD_eq x).mp hx
    have hexN : ∃ N : ℕ, x ∈ Gn N ∧ S ⊆ Gn N := by
      have hS_ex : ∀ y : ↥S, ∃ ny, (y : ℝ) ∈ Gn ny := fun y => (hD_eq y.1).mp (hSD y.1 y.2)
      choose ny hny using hS_ex
      let N := max nx (Finset.univ.sup ny)
      refine ⟨N, hGn_mono (le_max_left _ _) hnx, fun y hy => ?_⟩
      exact hGn_mono (le_trans (Finset.le_sup (Finset.mem_univ (⟨y, hy⟩ : ↥S)))
        (le_max_right _ _)) (hny ⟨y, hy⟩)
    obtain ⟨N, hxN, hSN⟩ := hexN
    have hsum_lim : Tendsto (fun k => ∑ y ∈ S, f y * Fn (φ k) x y) atTop
        (𝓝 (∑ y ∈ S, f y * F x y)) := by
      refine tendsto_finset_sum_real S (fun y hy => ?_)
      have hne : ¬(x = 0 ∧ y = 0) := by
        rintro ⟨rfl, rfl⟩; exact hno0 rfl hy
      exact (hF_lim x hx y (hSD y hy) hne).const_mul (f y)
    refine ge_of_tendsto hsum_lim ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hNφ : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
    have hSφ : S ⊆ Gn (φ k) := Finset.Subset.trans hSN (hGn_mono hNφ)
    have hxφ : x ∈ Gn (φ k) := hGn_mono hNφ hxN
    let f' : ℝ → ℝ := fun y => if y ∈ S then f y else 0
    have hf'_ebm : IsEBM (Gn (φ k)) f' := by
      refine ⟨?_, ?_⟩
      · rw [← Finset.sum_subset hSφ (fun y _ hy => by simp [f', hy])]
        simpa [f'] using hf.1
      · intro lam hlam
        rw [← Finset.sum_subset hSφ (fun y _ hy => by simp [f', hy])]
        have hcon : ∑ y ∈ S, f' y / (y + lam) = ∑ y ∈ S, f y / (y + lam) :=
          Finset.sum_congr rfl (fun y hy => by simp [f', hy])
        rw [hcon]; exact hf.2 lam hlam
    have hge := hFn_col (φ k) x hxφ f' hf'_ebm
    rw [← Finset.sum_subset hSφ (fun y _ hy => by simp [f', hy])] at hge
    simpa [f'] using hge
  -- Limit values of normalization and separation
  have hD_nonneg : ∀ x ∈ D, 0 ≤ x := by
    intro x hx; obtain ⟨n, hxn⟩ := (hD_eq x).mp hx; exact hGn_nonneg n x hxn
  have h0D : (0 : ℝ) ∈ D := hD_mem_of_Gn (h0_in 0)
  have h1D : (1 : ℝ) ∈ D := hD_mem_of_Gn (h1_in 0)
  have hzD : z ∈ D := hD_mem_of_Gn (hz_in 0)
  have h1mzD : 1 - z ∈ D := hD_mem_of_Gn (h1mz_in 0)
  have hαD : α ∈ D := hD_mem_of_Gn (hα_in 0)
  have hβD : β ∈ D := hD_mem_of_Gn (hβ_in 0)
  have hhalfD : (1 - z) / 2 ∈ D := hD_mem_of_Gn (hhalf_in 0)
  have hMD : M ∈ D := hD_mem_of_Gn (hM_in 0)
  have hF_norm0 : (1 - z) * F 0 1 + z * F 1 0 = 0 := by
    have hlim := ((hF_lim 0 h0D 1 h1D (by simp)).const_mul (1 - z)).add
      ((hF_lim 1 h1D 0 h0D (by simp)).const_mul z)
    have hconst : (fun k => (1 - z) * Fn (φ k) 0 1 + z * Fn (φ k) 1 0) = fun _ => 0 := by
      ext k; exact hFn_norm0 (φ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hF_norm1 : F 1 1 = 1 := by
    have hlim := hF_lim 1 h1D 1 h1D (by simp)
    have hconst : (fun k => Fn (φ k) 1 1) = fun _ => 1 := by ext k; exact hFn_norm1 (φ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hF_αβ_le : F α β ≤ 0 :=
    le_of_tendsto (hF_lim α hαD β hβD (by simp [hα0.ne']))
      (Eventually.of_forall (fun k => (hFn_neg (φ k)).le))
  -- Monotonicity, concavity, and constancy on `D`
  have hMonoX_all : ∀ y ∈ D, 0 < y → ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≤ x₂ → F x₁ y ≤ F x₂ y := by
    intro y hy hy0 x₁ hx₁ x₂ hx₂ hx12
    refine isDualEBM_mono (fun u hu => ?_) (hF_dualX y hy {x₁, x₂} (fun u hu => ?_)
      (fun h => (hy0.ne' h).elim)) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hx12
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact hD_nonneg _ (by assumption)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
  have hMonoY_all : ∀ x ∈ D, 0 < x → ∀ y₁ ∈ D, ∀ y₂ ∈ D, y₁ ≤ y₂ → F x y₁ ≤ F x y₂ := by
    intro x hx hx0 y₁ hy₁ y₂ hy₂ hy12
    refine isDualEBM_mono (fun u hu => ?_) (hF_dualY x hx {y₁, y₂} (fun u hu => ?_)
      (fun h => (hx0.ne' h).elim)) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hy12
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact hD_nonneg _ (by assumption)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
  have hConcX_pos : ∀ y ∈ D, 0 < y → ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, 0 < a → a < b → b < c →
      (c - b) * F a y + (b - a) * F c y ≤ (c - a) * F b y := by
    intro y hy hy0 a ha b hb c hc ha0 hab hbc
    refine isDualEBM_concave (fun u hu => ?_) (hF_dualX y hy {a, b, c} (fun u hu => ?_)
      (fun h => (hy0.ne' h).elim)) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hab hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact hD_nonneg _ (by assumption)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
  have hConcY_pos : ∀ x ∈ D, 0 < x → ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, 0 < a → a < b → b < c →
      (c - b) * F x a + (b - a) * F x c ≤ (c - a) * F x b := by
    intro x hx hx0 a ha b hb c hc ha0 hab hbc
    refine isDualEBM_concave (fun u hu => ?_) (hF_dualY x hx {a, b, c} (fun u hu => ?_)
      (fun h => (hx0.ne' h).elim)) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hab hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact hD_nonneg _ (by assumption)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
  -- Continuous extension `F̄` on `(0, ∞) × (0, ∞)` and anti-diagonal concavity
  obtain ⟨hExt_eq, hExt_cont⟩ := lowerRatExt_props hQ_in_D
    (fun y hy hy0 x₁ hx₁ x₂ hx₂ _ hx12 => hMonoX_all y hy hy0 x₁ hx₁ x₂ hx₂ hx12)
    (fun x hx hx0 y₁ hy₁ y₂ hy₂ _ hy12 => hMonoY_all x hx hx0 y₁ hy₁ y₂ hy₂ hy12)
    hConcX_pos hConcY_pos
  have hExt_row : ∀ q : ℚ, 0 < q → IsRatOpMon (fun x => lowerRatExt F x (q : ℝ)) := by
    intro q hq S hS f hf
    have hSD : ∀ x ∈ S.image (fun r : ℚ => (r : ℝ)), x ∈ D := by
      intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx; exact hQ_in_D r (hS r hr)
    have hrew : ∑ x ∈ S.image (fun r : ℚ => (r : ℝ)), f x * lowerRatExt F x (q : ℝ) =
        ∑ x ∈ S.image (fun r : ℚ => (r : ℝ)), f x * F x (q : ℝ) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      rw [hExt_eq (r : ℝ) (hQ_in_D r (hS r hr)) (q : ℝ) (hQ_in_D q hq)
        (by exact_mod_cast hS r hr) (by exact_mod_cast hq)]
    rw [hrew]
    exact hF_dualX (q : ℝ) (hQ_in_D q hq) _ hSD (fun h => by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      linarith) f hf
  have hExt_col : ∀ q : ℚ, 0 < q → IsRatOpMon (fun y => lowerRatExt F (q : ℝ) y) := by
    intro q hq S hS f hf
    have hSD : ∀ y ∈ S.image (fun r : ℚ => (r : ℝ)), y ∈ D := by
      intro y hy; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy; exact hQ_in_D r (hS r hr)
    have hrew : ∑ y ∈ S.image (fun r : ℚ => (r : ℝ)), f y * lowerRatExt F (q : ℝ) y =
        ∑ y ∈ S.image (fun r : ℚ => (r : ℝ)), f y * F (q : ℝ) y := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      rw [hExt_eq (q : ℝ) (hQ_in_D q hq) (r : ℝ) (hQ_in_D r (hS r hr))
        (by exact_mod_cast hq) (by exact_mod_cast hS r hr)]
    rw [hrew]
    exact hF_dualY (q : ℝ) (hQ_in_D q hq) _ hSD (fun h => by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      linarith) f hf
  -- Boundary limit along anti-diagonal `η = 1 / (m + K) → 0+` gives `0 ≤ F(z, 1 - z)`
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 / min z (1 - z)) 4)
  have hhalf_rat : ((1 / 2 : ℚ) : ℝ) ∈ D := hQ_in_D (1 / 2) (by norm_num)
  have hF_z1mz_nonneg : 0 ≤ F z (1 - z) := by
    have hη_ineq : ∀ m : ℕ,
        let ηq : ℚ := 1 / ((m : ℚ) + (K : ℚ) + 1)
        let η : ℝ := (ηq : ℝ)
        let θ : ℝ := (z - η) / (1 - 2 * η)
        (1 - θ) * (F 0 1 - 2 * η * (F 0 1 - F 0 ((1 / 2 : ℚ) : ℝ))) +
          θ * (F 1 0 - 2 * η * (F 1 0 - F ((1 / 2 : ℚ) : ℝ) 0)) ≤ F z (1 - z) := by
      intro m ηq η θ
      have hη_pos_q : (0 : ℚ) < ηq := by dsimp only [ηq]; positivity
      have hη_pos : 0 < η := by dsimp only [η]; exact_mod_cast hη_pos_q
      have hη_lt_min : η < min z (1 - z) / 2 := by
        have hK1 : 2 / min z (1 - z) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
        have hmin0 : 0 < min z (1 - z) := lt_min hz0 h1mz
        have hden : 2 / min z (1 - z) < (m : ℝ) + (K : ℝ) + 1 := by linarith
        have hη_eq : η = 1 / ((m : ℝ) + (K : ℝ) + 1) := by dsimp only [η, ηq]; push_cast; rfl
        rw [hη_eq, div_lt_div_iff₀ (by positivity) zero_lt_two]
        have hmul : 2 < ((m : ℝ) + (K : ℝ) + 1) * min z (1 - z) := by
          have := (div_lt_iff₀ hmin0).mp hden; linarith
        linarith
      have hη_lt_half : η < 1 / 2 := by
        have hK2 : 4 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
        have hη_eq : η = 1 / ((m : ℝ) + (K : ℝ) + 1) := by dsimp only [η, ηq]; push_cast; rfl
        rw [hη_eq, div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
      have hη_lt_z : η < z := lt_of_lt_of_le hη_lt_min (by linarith [min_le_left z (1 - z)])
      have hη_lt_1mz : η < 1 - z := lt_of_lt_of_le hη_lt_min (by linarith [min_le_right z (1 - z)])
      have h1m2η : 0 < 1 - 2 * η := by linarith
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hη_lt_z) h1m2η
      have hθ1 : θ < 1 := by dsimp only [θ]; rw [div_lt_one h1m2η]; linarith
      have hcomb_z : (1 - θ) * η + θ * (1 - η) = z := by
        have hne : 1 - 2 * η ≠ 0 := h1m2η.ne'
        calc (1 - θ) * η + θ * (1 - η) = η + θ * (1 - 2 * η) := by ring
          _ = η + (z - η) := by dsimp only [θ]; rw [div_mul_cancel₀ _ hne]
          _ = z := by ring
      have hconc := separately_opMon_antidiag_concave hExt_cont hExt_row hExt_col
        hη_pos (by linarith) (by linarith : 0 < 1 - η) (by linarith) hθ0 hθ1
      rw [hcomb_z] at hconc
      have h1mη_q : (0 : ℚ) < 1 - ηq := by
        have h1m : (0 : ℝ) < ((1 - ηq : ℚ) : ℝ) := by
          push_cast; linarith [show (ηq : ℝ) = η from rfl]
        exact_mod_cast h1m
      have h1mη_D : 1 - η ∈ D := by
        have : (1 - η) = ((1 - ηq : ℚ) : ℝ) := by push_cast; rfl
        rw [this]; exact hQ_in_D (1 - ηq) h1mη_q
      have hη_D : η ∈ D := hQ_in_D ηq hη_pos_q
      have h1m1m : 1 - (1 - η) = η := by ring
      rw [h1m1m] at hconc
      rw [hExt_eq η hη_D (1 - η) h1mη_D hη_pos (by linarith),
        hExt_eq (1 - η) h1mη_D η hη_D (by linarith) hη_pos,
        hExt_eq z hzD (1 - z) h1mzD hz0 h1mz] at hconc
      have hsub1 : F 0 (1 - η) ≤ F η (1 - η) :=
        hMonoX_all (1 - η) h1mη_D (by linarith) 0 h0D η hη_D hη_pos.le
      have hsub2 : F (1 - η) 0 ≤ F (1 - η) η :=
        hMonoY_all (1 - η) h1mη_D (by linarith) 0 h0D η hη_D hη_pos.le
      have hbd_y : F 0 1 - 2 * η * (F 0 1 - F 0 ((1 / 2 : ℚ) : ℝ)) ≤ F 0 (1 - η) := by
        have hc := isDualEBM_concave (G := {((1 / 2 : ℚ) : ℝ), 1 - η, 1})
          (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> [norm_num; linarith; norm_num])
          (hF_dualY 0 h0D {((1 / 2 : ℚ) : ℝ), 1 - η, 1}
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption)
            (fun _ h0m => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h0m
              rcases h0m with h | h | h <;> [norm_num at h; linarith; norm_num at h]))
          (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (by push_cast; linarith) (by linarith)
        push_cast at hc ⊢; linarith
      have hbd_x : F 1 0 - 2 * η * (F 1 0 - F ((1 / 2 : ℚ) : ℝ) 0) ≤ F (1 - η) 0 := by
        have hc := isDualEBM_concave (G := {((1 / 2 : ℚ) : ℝ), 1 - η, 1})
          (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> [norm_num; linarith; norm_num])
          (hF_dualX 0 h0D {((1 / 2 : ℚ) : ℝ), 1 - η, 1}
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption)
            (fun _ h0m => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h0m
              rcases h0m with h | h | h <;> [norm_num at h; linarith; norm_num at h]))
          (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (by push_cast; linarith) (by linarith)
        push_cast at hc ⊢; linarith
      have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
      have hA := mul_le_mul_of_nonneg_left (le_trans hbd_y hsub1) h1mθ.le
      have hB := mul_le_mul_of_nonneg_left (le_trans hbd_x hsub2) hθ0.le
      linarith [hA, hB, hconc]
    have hη_lim : Tendsto (fun m : ℕ => ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ)) atTop (𝓝 0) := by
      have hrew : (fun m : ℕ => ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ)) =
          fun m : ℕ => 1 / (((m + K : ℕ) : ℝ) + 1) := by
        ext m; push_cast; ring
      rw [hrew]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat K)
    have hθ_lim : Tendsto (fun m : ℕ =>
        (z - ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ)) /
          (1 - 2 * ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ))) atTop (𝓝 z) := by
      have hnum : Tendsto (fun m : ℕ => z - ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ))
          atTop (𝓝 (z - 0)) := tendsto_const_nhds.sub hη_lim
      have hden : Tendsto (fun m : ℕ => 1 - 2 * ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ))
          atTop (𝓝 (1 - 2 * 0)) := tendsto_const_nhds.sub (hη_lim.const_mul 2)
      have h10 : (1 : ℝ) - 2 * 0 ≠ 0 := by norm_num
      simpa [Pi.div_def] using hnum.div hden h10
    have hLHS_lim : Tendsto (fun m : ℕ =>
        let η : ℝ := ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ)
        let θ : ℝ := (z - η) / (1 - 2 * η)
        (1 - θ) * (F 0 1 - 2 * η * (F 0 1 - F 0 ((1 / 2 : ℚ) : ℝ))) +
          θ * (F 1 0 - 2 * η * (F 1 0 - F ((1 / 2 : ℚ) : ℝ) 0)))
        atTop (𝓝 ((1 - z) * F 0 1 + z * F 1 0)) := by
      have hA : Tendsto (fun m : ℕ =>
          F 0 1 - 2 * ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ) *
            (F 0 1 - F 0 ((1 / 2 : ℚ) : ℝ))) atTop (𝓝 (F 0 1)) := by
        simpa using tendsto_const_nhds.sub ((hη_lim.const_mul 2).mul_const _)
      have hB : Tendsto (fun m : ℕ =>
          F 1 0 - 2 * ((1 / ((m : ℚ) + (K : ℚ) + 1) : ℚ) : ℝ) *
            (F 1 0 - F ((1 / 2 : ℚ) : ℝ) 0)) atTop (𝓝 (F 1 0)) := by
        simpa using tendsto_const_nhds.sub ((hη_lim.const_mul 2).mul_const _)
      exact ((tendsto_const_nhds.sub hθ_lim).mul hA).add (hθ_lim.mul hB)
    rw [hF_norm0] at hLHS_lim
    exact le_of_tendsto_of_tendsto hLHS_lim tendsto_const_nhds (Eventually.of_forall hη_ineq)
  -- Final 4-line constancy contradiction via `isDualEBM_const_pos_of_eq`
  have hchain1 : F z (1 - z) ≤ F α (1 - z) :=
    hMonoX_all (1 - z) h1mzD h1mz z hzD α hαD (by dsimp only [α]; linarith)
  have hchain2 : F α (1 - z) ≤ F α β :=
    hMonoY_all α hαD hα0 (1 - z) h1mzD β hβD (by dsimp only [β]; linarith)
  have hFz : F z (1 - z) = 0 := by linarith
  have hFα1mz : F α (1 - z) = 0 := by linarith
  have hFαβ : F α β = 0 := by linarith
  have hconstX : ∀ y ∈ D, 0 < y → ∀ a ∈ D, ∀ b ∈ D, 0 < a → a < b → F a y = F b y →
      ∀ x ∈ D, 0 < x → F x y = F a y := by
    intro y hy hy0 a ha b hb ha0 hab heq x hx hx0
    exact isDualEBM_const_pos_of_eq (G := {a, b, x})
      (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> linarith)
      (hF_dualX y hy {a, b, x}
        (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption)
        (fun h => (hy0.ne' h).elim))
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ha0 hab heq x
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hx0
  have hconstY : ∀ x ∈ D, 0 < x → ∀ a ∈ D, ∀ b ∈ D, 0 < a → a < b → F x a = F x b →
      ∀ y ∈ D, 0 < y → F x y = F x a := by
    intro x hx hx0 a ha b hb ha0 hab heq y hy hy0
    exact isDualEBM_const_pos_of_eq (G := {a, b, y})
      (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> linarith)
      (hF_dualY x hx {a, b, y}
        (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption)
        (fun h => (hx0.ne' h).elim))
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ha0 hab heq y
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hy0
  have hFM_1mz : F M (1 - z) = 0 := by
    have := hconstX (1 - z) h1mzD h1mz z hzD α hαD hz0 (by dsimp only [α]; linarith)
      (by linarith) M hMD (by linarith)
    linarith
  have hFα_1 : F α 1 = 0 := by
    have := hconstY α hαD hα0 (1 - z) h1mzD β hβD h1mz (by dsimp only [β]; linarith)
      (by linarith) 1 h1D zero_lt_one
    linarith
  have hFα_half : F α ((1 - z) / 2) = 0 := by
    have := hconstY α hαD hα0 (1 - z) h1mzD β hβD h1mz (by dsimp only [β]; linarith)
      (by linarith) ((1 - z) / 2) hhalfD (by linarith)
    linarith
  have hFM_half_ge : 0 ≤ F M ((1 - z) / 2) := by
    rw [← hFα_half]
    exact hMonoX_all ((1 - z) / 2) hhalfD (by linarith) α hαD M hMD (by linarith)
  have hFM_half_le : F M ((1 - z) / 2) ≤ 0 := by
    rw [← hFM_1mz]
    exact hMonoY_all M hMD (by linarith) ((1 - z) / 2) hhalfD (1 - z) h1mzD (by linarith)
  have hFM_1 : F M 1 = 0 := by
    have := hconstY M hMD (by linarith) ((1 - z) / 2) hhalfD (1 - z) h1mzD (by linarith)
      (by linarith) (by linarith) 1 h1D zero_lt_one
    linarith
  by_cases h1α : 1 ≤ α
  · have hle := hMonoX_all 1 h1D zero_lt_one 1 h1D α hαD h1α
    linarith
  · push Not at h1α
    have hle := hMonoX_all 1 h1D zero_lt_one 1 h1D M hMD (by linarith)
    linarith

end

end Papers.arxiv_2507_04015
