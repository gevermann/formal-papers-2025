module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.CoppersmithWinograd
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# First-Power Coppersmith–Winograd Laser Method

Executes the first-power Behrend / Salem–Spencer laser method on $CW_q^{\otimes N}$ and combines
it with Schönhage's asymptotic sum inequality (`rectRankOmega_le_of_isDegen_dsum`) to obtain the
rectangular matrix multiplication exponent bound `rectRankOmega_le_cw1`.

## Main results

* `Papers.arxiv_2511_04775.rectRankOmega_le_cw1`: first-power Coppersmith–Winograd rectangular
  exponent upper bound over any field of characteristic zero.
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Tensor Finset

section LaserMethod

/-- Pure real-arithmetic step converting the Behrend + Salem–Spencer counting bound into the
explicit lower bound on the number `m` of surviving independent blocks. -/
private theorem cw_laser_behrend_calc {N Dmax M Bcard Tcard minS m : ℕ}
    (hDmax_pos : 1 ≤ Dmax) (hDmax_le_6 : Dmax ≤ 6 ^ N) (hM_eq : M = 4 * Dmax + 1)
    (hBcard : Bcard = rothNumberNat (2 * Dmax)) (hT_lb_nat : minS * Dmax ≤ Tcard)
    (hm_nat : Bcard * Tcard * (Dmax + 1) ≤ M * M * M * m) :
    (1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) * (minS : ℝ) ≤ m := by
  have hbeh : (2 * Dmax : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * Dmax : ℕ))) ≤ Bcard := by
    rw [hBcard]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using Behrend.roth_lower_bound (N := 2 * Dmax)
  have hlog_mono : Real.log ((2 * Dmax : ℕ) : ℝ) ≤ Real.log (2 * (6 : ℝ) ^ N) := by
    refine Real.log_le_log (by exact_mod_cast (show 0 < 2 * Dmax by omega)) ?_
    have : (2 * Dmax : ℕ) ≤ 2 * 6 ^ N := Nat.mul_le_mul_left 2 hDmax_le_6
    exact_mod_cast this
  have hexp_mono : Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) ≤
      Real.exp (-4 * Real.sqrt (Real.log ((2 * Dmax : ℕ) : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have := Real.sqrt_le_sqrt hlog_mono
    linarith
  have hB_lb : (2 * (Dmax : ℝ)) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) ≤
      (Bcard : ℝ) := by
    have hDnn : (0 : ℝ) ≤ 2 * (Dmax : ℝ) := by positivity
    calc (2 * (Dmax : ℝ)) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)))
        ≤ (2 * (Dmax : ℝ)) * Real.exp (-4 * Real.sqrt (Real.log ((2 * Dmax : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_mono hDnn
      _ ≤ Bcard := hbeh
  have hT_lb : (minS : ℝ) * (Dmax : ℝ) ≤ (Tcard : ℝ) := by exact_mod_cast hT_lb_nat
  have hM_le : (M : ℝ) ≤ 5 * (Dmax : ℝ) := by
    have : M ≤ 5 * Dmax := by omega
    exact_mod_cast this
  have hDmax_posR : (0 : ℝ) < Dmax := by exact_mod_cast hDmax_pos
  have hmR : (Bcard : ℝ) * (Tcard : ℝ) * ((Dmax : ℝ) + 1) ≤ (M : ℝ) ^ 3 * (m : ℝ) := by
    have : ((Bcard * Tcard * (Dmax + 1) : ℕ) : ℝ) ≤ ((M * M * M * m : ℕ) : ℝ) := by
      exact_mod_cast hm_nat
    push_cast at this
    linarith
  have hM3 : (M : ℝ) ^ 3 ≤ 100 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1) := by
    have h2 : (M : ℝ) ≤ 4 * ((Dmax : ℝ) + 1) := by
      have : M ≤ 4 * (Dmax + 1) := by omega
      exact_mod_cast this
    have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) ^ 3 = (M : ℝ) * (M : ℝ) * (M : ℝ) := by ring
      _ ≤ (5 * (Dmax : ℝ)) * (5 * (Dmax : ℝ)) * (4 * ((Dmax : ℝ) + 1)) := by gcongr
      _ = 100 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1) := by ring
  have hprod_lb : (2 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1)) *
      (Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) * (minS : ℝ)) ≤
      (M : ℝ) ^ 3 * (m : ℝ) := by
    have h1 : (2 * (Dmax : ℝ)) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) *
        ((minS : ℝ) * (Dmax : ℝ)) * ((Dmax : ℝ) + 1) ≤
        (Bcard : ℝ) * (Tcard : ℝ) * ((Dmax : ℝ) + 1) := by
      have hmul12 := mul_le_mul hB_lb hT_lb (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul12 (by positivity)
    linarith [h1.trans hmR]
  have hpos_fac : 0 < 100 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1) := by positivity
  have hfinal : (100 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1)) *
      ((1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) * (minS : ℝ)) ≤
      (100 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1)) * (m : ℝ) := by
    have hL : (100 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1)) *
        ((1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) * (minS : ℝ)) =
        (2 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1)) *
          (Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) * (minS : ℝ)) := by ring
    rw [hL]
    exact hprod_lb.trans (mul_le_mul_of_nonneg_right hM3 (Nat.cast_nonneg m))
  exact le_of_mul_le_mul_left hfinal hpos_fac

/-- Combinatorial Behrend / Salem–Spencer hash extraction: produces a large subset `G` of
compatible block-index triples with unique off-diagonal compatibility. -/
private theorem cw_laser_good_subset {N n₁ n₂ n₃ d₁ d₂ d₃ : ℕ}
    (hsum : n₁ + n₂ + n₃ + d₁ + d₂ + d₃ = N) :
    let SX := tripleSet N (n₃ + d₂ + d₃) (n₁ + n₂) d₁
    let SY := tripleSet N (n₁ + d₁ + d₃) (n₂ + n₃) d₂
    let SZ := tripleSet N (n₂ + d₁ + d₂) (n₁ + n₃) d₃
    ∃ G : Finset ((Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 3)),
      (∀ g ∈ G, g.1 ∈ SX ∧ g.2.1 ∈ SY ∧ g.2.2 ∈ SZ ∧
        ∀ t : Fin N, (g.1 t).val + (g.2.1 t).val + (g.2.2 t).val = 2) ∧
      (1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) *
        (min SX.card (min SY.card SZ.card) : ℝ) ≤ G.card ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, ∀ g₃ ∈ G,
        (∀ t : Fin N, (g₁.1 t).val + (g₂.2.1 t).val + (g₃.2.2 t).val = 2) →
        g₁ = g₂ ∧ g₂ = g₃) := by
  classical
  set SX := tripleSet N (n₃ + d₂ + d₃) (n₁ + n₂) d₁
  set SY := tripleSet N (n₁ + d₁ + d₃) (n₂ + n₃) d₂
  set SZ := tripleSet N (n₂ + d₁ + d₂) (n₁ + n₃) d₃
  let Tcomp : Finset ((Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 3)) :=
    (SX ×ˢ SY ×ˢ SZ).filter fun p => ∀ t : Fin N, (p.1 t).val + (p.2.1 t).val + (p.2.2 t).val = 2
  -- Show `Tcomp` is nonempty by exhibiting a canonical partition of `Fin N`.
  let I0 : Fin N → Fin 3 := fun t =>
    if t.val < n₁ then 1 else if t.val < n₁ + n₂ then 1 else if t.val < n₁ + n₂ + n₃ then 0
    else if t.val < n₁ + n₂ + n₃ + d₁ then 2 else 0
  let J0 : Fin N → Fin 3 := fun t =>
    if t.val < n₁ then 0 else if t.val < n₁ + n₂ then 1 else if t.val < n₁ + n₂ + n₃ then 1
    else if t.val < n₁ + n₂ + n₃ + d₁ then 0 else if t.val < n₁ + n₂ + n₃ + d₁ + d₂ then 2 else 0
  let K0 : Fin N → Fin 3 := fun t =>
    if t.val < n₁ then 1 else if t.val < n₁ + n₂ then 0 else if t.val < n₁ + n₂ + n₃ then 1
    else if t.val < n₁ + n₂ + n₃ + d₁ + d₂ then 0 else 2
  have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ N →
      (Finset.univ.filter fun t : Fin N => a ≤ t.val ∧ t.val < b).card = b - a :=
        fun a b hab hb => by
    have heq : (Finset.univ.filter fun t : Fin N => a ≤ t.val ∧ t.val < b) =
        (Finset.Ico a b).attach.map ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hb⟩,
          fun x y h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨t.val, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, Fin.ext rfl⟩,
        fun ⟨⟨v, hv⟩, hvt⟩ => by subst hvt; exact Finset.mem_Ico.mp hv⟩
    rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  have hT0 : (I0, J0, K0) ∈ Tcomp := by
    have hI0 : I0 ∈ SX := by
      simp only [SX, mem_tripleSet]
      have h1 : (Finset.univ.filter fun t => I0 t = 1) =
          Finset.univ.filter fun t : Fin N => 0 ≤ t.val ∧ t.val < n₁ + n₂ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, I0]; split_ifs <;> omega
      have h2 : (Finset.univ.filter fun t => I0 t = 2) =
          Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ + d₁ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, I0]; split_ifs <;> omega
      have h0 : (Finset.univ.filter fun t => I0 t = 0) =
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ ≤ t.val ∧ t.val < n₁ + n₂ + n₃) ∪
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ + d₁ ≤ t.val ∧ t.val < N) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, I0]
        split_ifs <;> omega
      have hd0 : Disjoint
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ ≤ t.val ∧ t.val < n₁ + n₂ + n₃)
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ + d₁ ≤ t.val ∧ t.val < N) :=
        Finset.disjoint_left.mpr fun t ha hb => by simp only [Finset.mem_filter] at ha hb; omega
      rw [h0, h1, h2, Finset.card_union_of_disjoint hd0, hcard_Ico _ _ (by omega) (by omega),
        hcard_Ico _ _ (by omega) (by omega), hcard_Ico _ _ (by omega) (by omega),
        hcard_Ico _ _ (by omega) (by omega)]
      omega
    have hJ0 : J0 ∈ SY := by
      simp only [SY, mem_tripleSet]
      have h1 : (Finset.univ.filter fun t => J0 t = 1) =
          Finset.univ.filter fun t : Fin N => n₁ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, J0]; split_ifs <;> omega
      have h2 : (Finset.univ.filter fun t => J0 t = 2) =
          Finset.univ.filter fun t : Fin N =>
            n₁ + n₂ + n₃ + d₁ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ + d₁ + d₂ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, J0]; split_ifs <;> omega
      have h0 : (Finset.univ.filter fun t => J0 t = 0) =
          (Finset.univ.filter fun t : Fin N => 0 ≤ t.val ∧ t.val < n₁) ∪
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ + d₁) ∪
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ + d₁ + d₂ ≤ t.val ∧ t.val < N) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, J0]
        split_ifs <;> omega
      have hd1 : Disjoint (Finset.univ.filter fun t : Fin N => 0 ≤ t.val ∧ t.val < n₁)
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ + d₁) :=
        Finset.disjoint_left.mpr fun t ha hb => by simp only [Finset.mem_filter] at ha hb; omega
      have hd2 : Disjoint ((Finset.univ.filter fun t : Fin N => 0 ≤ t.val ∧ t.val < n₁) ∪
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ + d₁))
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ + d₁ + d₂ ≤ t.val ∧ t.val < N) :=
        Finset.disjoint_left.mpr fun t ha hb => by
          simp only [Finset.mem_union, Finset.mem_filter] at ha hb; omega
      rw [h0, h1, h2, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hcard_Ico _ _ (by omega) (by omega), hcard_Ico _ _ (by omega) (by omega),
        hcard_Ico _ _ (by omega) (by omega), hcard_Ico _ _ (by omega) (by omega),
        hcard_Ico _ _ (by omega) (by omega)]
      omega
    have hK0 : K0 ∈ SZ := by
      simp only [SZ, mem_tripleSet]
      have h2 : (Finset.univ.filter fun t => K0 t = 2) =
          Finset.univ.filter fun t : Fin N => n₁ + n₂ + n₃ + d₁ + d₂ ≤ t.val ∧ t.val < N := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, K0]; split_ifs <;> omega
      have h1 : (Finset.univ.filter fun t => K0 t = 1) =
          (Finset.univ.filter fun t : Fin N => 0 ≤ t.val ∧ t.val < n₁) ∪
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ ≤ t.val ∧ t.val < n₁ + n₂ + n₃) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, K0]
        split_ifs <;> omega
      have h0 : (Finset.univ.filter fun t => K0 t = 0) =
          (Finset.univ.filter fun t : Fin N => n₁ ≤ t.val ∧ t.val < n₁ + n₂) ∪
          (Finset.univ.filter fun t : Fin N =>
            n₁ + n₂ + n₃ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ + d₁ + d₂) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, K0]
        split_ifs <;> omega
      have hd1 : Disjoint (Finset.univ.filter fun t : Fin N => 0 ≤ t.val ∧ t.val < n₁)
          (Finset.univ.filter fun t : Fin N => n₁ + n₂ ≤ t.val ∧ t.val < n₁ + n₂ + n₃) :=
        Finset.disjoint_left.mpr fun t ha hb => by simp only [Finset.mem_filter] at ha hb; omega
      have hd0 : Disjoint (Finset.univ.filter fun t : Fin N => n₁ ≤ t.val ∧ t.val < n₁ + n₂)
          (Finset.univ.filter fun t : Fin N =>
            n₁ + n₂ + n₃ ≤ t.val ∧ t.val < n₁ + n₂ + n₃ + d₁ + d₂) :=
        Finset.disjoint_left.mpr fun t ha hb => by simp only [Finset.mem_filter] at ha hb; omega
      rw [h0, h1, h2, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
        hcard_Ico _ _ (by omega) (by omega), hcard_Ico _ _ (by omega) (by omega),
        hcard_Ico _ _ (by omega) (by omega), hcard_Ico _ _ (by omega) (by omega),
        hcard_Ico _ _ (by omega) (by omega)]
      omega
    simp only [Tcomp, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hI0, hJ0, hK0⟩, fun t => ?_⟩
    simp only [I0, J0, K0]
    split_ifs <;> simp; omega
  -- Degree uniformity across `SX`, `SY`, `SZ` via coordinate permutations.
  let degX (I : Fin N → Fin 3) : ℕ := (Tcomp.filter fun p => p.1 = I).card
  let degY (J : Fin N → Fin 3) : ℕ := (Tcomp.filter fun p => p.2.1 = J).card
  let degZ (K : Fin N → Fin 3) : ℕ := (Tcomp.filter fun p => p.2.2 = K).card
  have hperm_mem : ∀ {a b c : ℕ} (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin 3),
      f ∈ tripleSet N a b c ↔ (fun t => f (σ t)) ∈ tripleSet N a b c := fun σ f => by
    simp only [mem_tripleSet]
    have hc : ∀ v : Fin 3, (Finset.univ.filter fun t => f (σ t) = v).card =
        (Finset.univ.filter fun t => f t = v).card := fun v =>
      Finset.card_bij (fun t _ => σ t)
        (fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht)
        (fun _ _ _ _ h => σ.injective h)
        (fun u hu => ⟨σ.symm u, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; simpa using hu,
          σ.apply_symm_apply u⟩)
    simp only [hc]
  have hdegX_eq : ∀ I ∈ SX, degX I = degX I0 := by
    intro I hI
    have hI0 : I0 ∈ SX := (Finset.mem_product.mp (Finset.mem_filter.mp hT0).1).1
    obtain ⟨σ, hσ⟩ := exists_perm_of_mem_tripleSet hI0 hI
    refine Finset.card_bij (fun p _ => (fun t => p.1 (σ.symm t), fun t => p.2.1 (σ.symm t),
      fun t => p.2.2 (σ.symm t))) ?_ ?_ ?_
    · intro ⟨I', J', K'⟩ hp
      simp only [Finset.mem_filter, Tcomp, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨hI', hJ', hK'⟩, hcomp⟩, rfl⟩
      refine ⟨⟨⟨(hperm_mem σ.symm I').mp hI', (hperm_mem σ.symm J').mp hJ',
        (hperm_mem σ.symm K').mp hK'⟩, fun t => hcomp (σ.symm t)⟩, ?_⟩
      funext t; simpa using (hσ (σ.symm t)).symm
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
      · simpa using congrFun heq.1 (σ t)
      · simpa using congrFun heq.2.1 (σ t)
      · simpa using congrFun heq.2.2 (σ t)
    · intro ⟨I', J', K'⟩ hp
      simp only [Finset.mem_filter, Tcomp, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hI', hJ', hK'⟩, hcomp⟩, rfl⟩
      refine ⟨(I, fun t => J' (σ t), fun t => K' (σ t)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Tcomp, Finset.mem_product]
        refine ⟨⟨⟨hI, (hperm_mem σ J').mp hJ', (hperm_mem σ K').mp hK'⟩, fun t => ?_⟩, trivial⟩
        rw [← hσ t]; exact hcomp (σ t)
      · refine Prod.ext (funext fun t => by simpa using (hσ (σ.symm t)).symm)
          (Prod.ext (funext fun t => by simp) (funext fun t => by simp))
  have hdegY_eq : ∀ J ∈ SY, degY J = degY J0 := by
    intro J hJ
    have hJ0 : J0 ∈ SY := (Finset.mem_product.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hT0).1).2).1
    obtain ⟨σ, hσ⟩ := exists_perm_of_mem_tripleSet hJ0 hJ
    refine Finset.card_bij (fun p _ => (fun t => p.1 (σ.symm t), fun t => p.2.1 (σ.symm t),
      fun t => p.2.2 (σ.symm t))) ?_ ?_ ?_
    · intro ⟨I', J', K'⟩ hp
      simp only [Finset.mem_filter, Tcomp, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨hI', hJ', hK'⟩, hcomp⟩, rfl⟩
      refine ⟨⟨⟨(hperm_mem σ.symm I').mp hI', (hperm_mem σ.symm J').mp hJ',
        (hperm_mem σ.symm K').mp hK'⟩, fun t => hcomp (σ.symm t)⟩, ?_⟩
      funext t; simpa using (hσ (σ.symm t)).symm
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
      · simpa using congrFun heq.1 (σ t)
      · simpa using congrFun heq.2.1 (σ t)
      · simpa using congrFun heq.2.2 (σ t)
    · intro ⟨I', J', K'⟩ hp
      simp only [Finset.mem_filter, Tcomp, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hI', hJ', hK'⟩, hcomp⟩, rfl⟩
      refine ⟨(fun t => I' (σ t), J, fun t => K' (σ t)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Tcomp, Finset.mem_product]
        refine ⟨⟨⟨(hperm_mem σ I').mp hI', hJ, (hperm_mem σ K').mp hK'⟩, fun t => ?_⟩, trivial⟩
        rw [← hσ t]; exact hcomp (σ t)
      · refine Prod.ext (funext fun t => by simp)
          (Prod.ext (funext fun t => by simpa using (hσ (σ.symm t)).symm)
            (funext fun t => by simp))
  have hdegZ_eq : ∀ K ∈ SZ, degZ K = degZ K0 := by
    intro K hK
    have hK0 : K0 ∈ SZ := (Finset.mem_product.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hT0).1).2).2
    obtain ⟨σ, hσ⟩ := exists_perm_of_mem_tripleSet hK0 hK
    refine Finset.card_bij (fun p _ => (fun t => p.1 (σ.symm t), fun t => p.2.1 (σ.symm t),
      fun t => p.2.2 (σ.symm t))) ?_ ?_ ?_
    · intro ⟨I', J', K'⟩ hp
      simp only [Finset.mem_filter, Tcomp, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨hI', hJ', hK'⟩, hcomp⟩, rfl⟩
      refine ⟨⟨⟨(hperm_mem σ.symm I').mp hI', (hperm_mem σ.symm J').mp hJ',
        (hperm_mem σ.symm K').mp hK'⟩, fun t => hcomp (σ.symm t)⟩, ?_⟩
      funext t; simpa using (hσ (σ.symm t)).symm
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
      · simpa using congrFun heq.1 (σ t)
      · simpa using congrFun heq.2.1 (σ t)
      · simpa using congrFun heq.2.2 (σ t)
    · intro ⟨I', J', K'⟩ hp
      simp only [Finset.mem_filter, Tcomp, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hI', hJ', hK'⟩, hcomp⟩, rfl⟩
      refine ⟨(fun t => I' (σ t), fun t => J' (σ t), K), ?_, ?_⟩
      · simp only [Finset.mem_filter, Tcomp, Finset.mem_product]
        refine ⟨⟨⟨(hperm_mem σ I').mp hI', (hperm_mem σ J').mp hJ', hK⟩, fun t => ?_⟩, trivial⟩
        rw [← hσ t]; exact hcomp (σ t)
      · refine Prod.ext (funext fun t => by simp)
          (Prod.ext (funext fun t => by simp)
            (funext fun t => by simpa using (hσ (σ.symm t)).symm))
  set DX := degX I0
  set DY := degY J0
  set DZ := degZ K0
  have hT_eq_X : Tcomp.card = SX.card * DX := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun p : (Fin N → Fin 3) × _ => p.1)
      (s := Tcomp) (t := SX) fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [h1, Finset.sum_congr rfl fun I hI => hdegX_eq I hI, Finset.sum_const, smul_eq_mul]
  have hT_eq_Y : Tcomp.card = SY.card * DY := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun p : (Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 3) => p.2.1)
      (s := Tcomp) (t := SY) fun p hp =>
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
    rw [h1, Finset.sum_congr rfl fun J hJ => hdegY_eq J hJ, Finset.sum_const, smul_eq_mul]
  have hT_eq_Z : Tcomp.card = SZ.card * DZ := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun p : (Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 3) => p.2.2)
      (s := Tcomp) (t := SZ) fun p hp =>
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
    rw [h1, Finset.sum_congr rfl fun K hK => hdegZ_eq K hK, Finset.sum_const, smul_eq_mul]
  have hDX_pos : 1 ≤ DX := Finset.card_pos.mpr ⟨(I0, J0, K0), by simp [hT0]⟩
  set Dmax : ℕ := max DX (max DY DZ)
  have hDmax_pos : 1 ≤ Dmax := hDX_pos.trans (le_max_left _ _)
  -- Upper bound `Dmax ≤ Tcomp.card ≤ 6 ^ N` (each coordinate has ≤ 6 valid triples).
  have hT_le_6 : Tcomp.card ≤ 6 ^ N := by
    let valid6 : Finset (Fin 3 × Fin 3 × Fin 3) :=
      Finset.univ.filter fun q => q.1.val + q.2.1.val + q.2.2.val = 2
    have hv6 : valid6.card = 6 := by decide
    have hinj : Tcomp.card ≤ (Fintype.card (Fin N →
      {q : Fin 3 × Fin 3 × Fin 3 // q ∈ valid6})) := by
      let enc : (Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 3) →
          Fin N → Fin 3 × Fin 3 × Fin 3 := fun p t => (p.1 t, p.2.1 t, p.2.2 t)
      have hcard_fn : Fintype.card (Fin N → {q : Fin 3 × Fin 3 × Fin 3 // q ∈ valid6}) = 6 ^ N := by
        simp [Fintype.card_pi, Fintype.card_coe, hv6]
      rw [hcard_fn]
      have hsub : Tcomp.image enc ⊆
          (Finset.univ : Finset (Fin N → Fin 3 × Fin 3 × Fin 3)).filter fun f =>
            ∀ t, f t ∈ valid6 := by
        intro f hf
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, valid6, enc]
        exact fun t => (Finset.mem_filter.mp hp).2 t
      have hinj_enc : Set.InjOn enc Tcomp := fun p₁ _ p₂ _ h => by
        refine Prod.ext (funext fun t => congrArg Prod.fst (congrFun h t))
          (Prod.ext (funext fun t => congrArg (fun q => q.2.1) (congrFun h t))
            (funext fun t => congrArg (fun q => q.2.2) (congrFun h t)))
      have hcard_filt : ((Finset.univ : Finset (Fin N → Fin 3 × Fin 3 × Fin 3)).filter fun f =>
          ∀ t, f t ∈ valid6).card = 6 ^ N := by
        have hpi : ((Finset.univ : Finset (Fin N → Fin 3 × Fin 3 × Fin 3)).filter fun f =>
            ∀ t, f t ∈ valid6) = Fintype.piFinset fun _ : Fin N => valid6 := by
          ext f; simp [Fintype.mem_piFinset]
        rw [hpi, Fintype.card_piFinset]
        simp [hv6]
      calc Tcomp.card = (Tcomp.image enc).card := (Finset.card_image_of_injOn hinj_enc).symm
        _ ≤ ((Finset.univ : Finset (Fin N → Fin 3 × Fin 3 × Fin 3)).filter fun f =>
              ∀ t, f t ∈ valid6).card := Finset.card_le_card hsub
        _ = 6 ^ N := hcard_filt
    simpa [Fintype.card_pi, Fintype.card_coe, hv6] using hinj
  have hDmax_le_6 : Dmax ≤ 6 ^ N := by
    have h1 : DX ≤ Tcomp.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : DY ≤ Tcomp.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h3 : DZ ≤ Tcomp.card := Finset.card_le_card (Finset.filter_subset _ _)
    exact (max_le h1 (max_le h2 h3)).trans hT_le_6
  -- Setup odd hash modulus `M = 4 * Dmax + 1` and Behrend 3-AP-free set `B ⊆ range (2 * Dmax)`.
  set M : ℕ := 4 * Dmax + 1
  have : NeZero M := ⟨by omega⟩
  have h2unit : IsUnit (2 : ZMod M) := by
    have h2' : IsUnit ((2 : ℕ) : ZMod M) := by
      rw [ZMod.isUnit_iff_coprime]
      have : M % 2 = 1 := by omega
      exact (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr this)
    simpa using h2'
  obtain ⟨u2, hu2⟩ := h2unit
  obtain ⟨B, hBsub, hBcard, hBap⟩ := rothNumberNat_spec (2 * Dmax)
  have hB_no_ap : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      (a : ZMod M) + (c : ZMod M) = 2 * (b : ZMod M) → a = b ∧ b = c := by
    intro a ha b hb c hc heq
    have ha' : a < 2 * Dmax := Finset.mem_range.mp (hBsub ha)
    have hb' : b < 2 * Dmax := Finset.mem_range.mp (hBsub hb)
    have hc' : c < 2 * Dmax := Finset.mem_range.mp (hBsub hc)
    have hnat : a + c = b + b := by
      have h1 : ((a + c : ℕ) : ZMod M) = ((2 * b : ℕ) : ZMod M) := by
        push_cast; exact heq
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    have hac : a = c := threeAPFree_iff_eq_right.mp hBap ha hb hc hnat
    omega
  -- Hash functions parameterized by `p = (u₀, u₁, w) : (ZMod M × ZMod M) × (Fin N → ZMod M)`.
  let hX (u₀ : ZMod M) (w : Fin N → ZMod M) (I : Fin N → Fin 3) : ZMod M :=
    u₀ + ∑ t : Fin N, ((I t).val : ZMod M) * w t
  let hY (u₁ : ZMod M) (w : Fin N → ZMod M) (J : Fin N → Fin 3) : ZMod M :=
    u₁ + ∑ t : Fin N, ((J t).val : ZMod M) * w t
  let hZ (u₀ u₁ : ZMod M) (w : Fin N → ZMod M) (K : Fin N → Fin 3) : ZMod M :=
    (u2⁻¹ : (ZMod M)ˣ) * (u₀ + u₁ + ∑ t : Fin N, ((2 - (K t).val : ℕ) : ZMod M) * w t)
  have hcompat_hash : ∀ (u₀ u₁ : ZMod M) (w : Fin N → ZMod M) (I J K : Fin N → Fin 3),
      (∀ t, (I t).val + (J t).val + (K t).val = 2) →
      hX u₀ w I + hY u₁ w J = 2 * hZ u₀ u₁ w K := by
    intro u₀ u₁ w I J K hcomp
    simp only [hX, hY, hZ]
    have hmul2 : (2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) *
        (u₀ + u₁ + ∑ t : Fin N, ((2 - (K t).val : ℕ) : ZMod M) * w t)) =
        u₀ + u₁ + ∑ t : Fin N, ((2 - (K t).val : ℕ) : ZMod M) * w t := by
      rw [← hu2, ← mul_assoc]; simp
    rw [hmul2]
    have hsum_eq : (∑ t : Fin N, ((I t).val : ZMod M) * w t) +
        (∑ t : Fin N, ((J t).val : ZMod M) * w t) =
        ∑ t : Fin N, ((2 - (K t).val : ℕ) : ZMod M) * w t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← add_mul]
      congr 1
      have ht : (I t).val + (J t).val = 2 - (K t).val := by have := hcomp t; omega
      rw [← Nat.cast_add, ht]
    linear_combination hsum_eq
  -- Goodness predicate for a triple `q = (I, J, K) ∈ Tcomp` under hash key `p = (u₀, u₁, w)`.
  let IsGood (p : (ZMod M × ZMod M) × (Fin N → ZMod M))
      (q : (Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 3)) : Prop :=
    ∃ b ∈ B,
      hX p.1.1 p.2 q.1 = (b : ZMod M) ∧ hY p.1.2 p.2 q.2.1 = (b : ZMod M) ∧
      (∀ q' ∈ Tcomp, q'.1 = q.1 → q' ≠ q → hY p.1.2 p.2 q'.2.1 ≠ (b : ZMod M)) ∧
      (∀ q' ∈ Tcomp, q'.2.1 = q.2.1 → q' ≠ q → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M)) ∧
      (∀ q' ∈ Tcomp, q'.2.2 = q.2.2 → q' ≠ q → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M))
  -- Lower bound the number of `(p, q)` pairs with `q ∈ Tcomp ∧ IsGood p q`.
  have hcount_per_qb : ∀ q ∈ Tcomp, ∀ b ∈ B,
      (Dmax + 1) * Fintype.card (Fin N → ZMod M) ≤
        M * (Finset.univ.filter fun p : (ZMod M × ZMod M) × (Fin N → ZMod M) =>
          hX p.1.1 p.2 q.1 = (b : ZMod M) ∧ hY p.1.2 p.2 q.2.1 = (b : ZMod M) ∧
          (∀ q' ∈ Tcomp, q'.1 = q.1 → q' ≠ q → hY p.1.2 p.2 q'.2.1 ≠ (b : ZMod M)) ∧
          (∀ q' ∈ Tcomp, q'.2.1 = q.2.1 → q' ≠ q → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M)) ∧
          (∀ q' ∈ Tcomp, q'.2.2 = q.2.2 → q' ≠ q → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M))).card := by
    intro ⟨I, J, K⟩ hq b _
    have hq_mem := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have hq_comp := (Finset.mem_filter.mp hq).2
    let u0Of (w : Fin N → ZMod M) : ZMod M := (b : ZMod M) - ∑ t, ((I t).val : ZMod M) * w t
    let u1Of (w : Fin N → ZMod M) : ZMod M := (b : ZMod M) - ∑ t, ((J t).val : ZMod M) * w t
    let badX : Finset (Fin N → ZMod M) :=
      (Tcomp.filter fun q' => q'.1 = I ∧ q' ≠ (I, J, K)).biUnion fun q' =>
        Finset.univ.filter fun w : Fin N → ZMod M =>
          ∑ t : Fin N, (((q'.2.1 t).val : ZMod M) - ((J t).val : ZMod M)) * w t = 0
    let badY : Finset (Fin N → ZMod M) :=
      (Tcomp.filter fun q' => q'.2.1 = J ∧ q' ≠ (I, J, K)).biUnion fun q' =>
        Finset.univ.filter fun w : Fin N → ZMod M =>
          ∑ t : Fin N, (((q'.1 t).val : ZMod M) - ((I t).val : ZMod M)) * w t = 0
    let badZ : Finset (Fin N → ZMod M) :=
      (Tcomp.filter fun q' => q'.2.2 = K ∧ q' ≠ (I, J, K)).biUnion fun q' =>
        Finset.univ.filter fun w : Fin N → ZMod M =>
          ∑ t : Fin N, (((q'.1 t).val : ZMod M) - ((I t).val : ZMod M)) * w t = 0
    let goodW : Finset (Fin N → ZMod M) := Finset.univ \ (badX ∪ badY ∪ badZ)
    have hgoodW_le : goodW.card ≤
        (Finset.univ.filter fun p : (ZMod M × ZMod M) × (Fin N → ZMod M) =>
          hX p.1.1 p.2 I = (b : ZMod M) ∧ hY p.1.2 p.2 J = (b : ZMod M) ∧
          (∀ q' ∈ Tcomp, q'.1 = I → q' ≠ (I, J, K) → hY p.1.2 p.2 q'.2.1 ≠ (b : ZMod M)) ∧
          (∀ q' ∈ Tcomp, q'.2.1 = J → q' ≠ (I, J, K) → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M)) ∧
          (∀ q' ∈ Tcomp, q'.2.2 = K → q' ≠ (I, J, K) → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M))).card := by
      refine Finset.card_le_card_of_injOn (fun w => ((u0Of w, u1Of w), w)) ?_
        (fun w₁ _ w₂ _ h => congrArg Prod.snd h)
      intro w hw
      simp only [Finset.mem_coe, goodW, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [hX, u0Of], by simp [hY, u1Of], ?_, ?_, ?_⟩
      · intro q' hq' hI' hne heq
        apply hw.1.1
        refine Finset.mem_biUnion.mpr ⟨q', Finset.mem_filter.mpr ⟨hq', hI', hne⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [hY, u1Of] at heq
        have : ∑ t, ((q'.2.1 t).val : ZMod M) * w t = ∑ t, ((J t).val : ZMod M) * w t := by
          linear_combination heq
        simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self]
      · intro q' hq' hJ' hne heq
        apply hw.1.2
        refine Finset.mem_biUnion.mpr ⟨q', Finset.mem_filter.mpr ⟨hq', hJ', hne⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [hX, u0Of] at heq
        have : ∑ t, ((q'.1 t).val : ZMod M) * w t = ∑ t, ((I t).val : ZMod M) * w t := by
          linear_combination heq
        simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self]
      · intro q' hq' hK' hne heq
        apply hw.2
        refine Finset.mem_biUnion.mpr ⟨q', Finset.mem_filter.mpr ⟨hq', hK', hne⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [hX, u0Of] at heq
        have : ∑ t, ((q'.1 t).val : ZMod M) * w t = ∑ t, ((I t).val : ZMod M) * w t := by
          linear_combination heq
        simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self]
    have hbadX : M * badX.card ≤ DX * Fintype.card (Fin N → ZMod M) := by
      have hsub := Finset.card_biUnion_le (s := Tcomp.filter fun q' => q'.1 = I ∧ q' ≠ (I, J, K))
        (t := fun q' => Finset.univ.filter fun w : Fin N → ZMod M =>
          ∑ t : Fin N, (((q'.2.1 t).val : ZMod M) - ((J t).val : ZMod M)) * w t = 0)
      calc M * badX.card
          ≤ ∑ q' ∈ Tcomp.filter (fun q' => q'.1 = I ∧ q' ≠ (I, J, K)),
              M * (Finset.univ.filter fun w : Fin N → ZMod M =>
                ∑ t : Fin N, (((q'.2.1 t).val : ZMod M) - ((J t).val : ZMod M)) * w t =
                  0).card := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left M hsub
        _ = ∑ _q' ∈ Tcomp.filter (fun q' => q'.1 = I ∧ q' ≠ (I, J, K)),
              Fintype.card (Fin N → ZMod M) := by
            refine Finset.sum_congr rfl fun q' hq' => ?_
            simp only [Finset.mem_filter] at hq'
            have hJne : q'.2.1 ≠ J := by
              intro hJeq
              apply hq'.2.2
              have hKeq : q'.2.2 = K := funext fun t => Fin.ext (by
                have h1 := (Finset.mem_filter.mp hq'.1).2 t
                have h2 := hq_comp t
                dsimp only at h2
                rw [hq'.2.1, hJeq] at h1; omega)
              exact Prod.ext hq'.2.1 (Prod.ext hJeq hKeq)
            obtain ⟨t₀, ht₀⟩ : ∃ t₀, q'.2.1 t₀ ≠ J t₀ := Function.ne_iff.mp hJne
            exact mul_card_dot_eq_zero_zmod _ t₀ (isUnit_sub_fin3_zmod ht₀)
        _ ≤ DX * Fintype.card (Fin N → ZMod M) := by
            rw [Finset.sum_const, smul_eq_mul]
            have hle : (Tcomp.filter fun q' => q'.1 = I ∧ q' ≠ (I, J, K)).card ≤ degX I :=
              Finset.card_le_card fun q' hq' =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq').1, (Finset.mem_filter.mp hq').2.1⟩
            rw [hdegX_eq I hq_mem.1] at hle
            exact Nat.mul_le_mul_right _ hle
    have hbadY : M * badY.card ≤ DY * Fintype.card (Fin N → ZMod M) := by
      have hsub := Finset.card_biUnion_le (s := Tcomp.filter fun q' => q'.2.1 = J ∧ q' ≠ (I, J, K))
        (t := fun q' => Finset.univ.filter fun w : Fin N → ZMod M =>
          ∑ t : Fin N, (((q'.1 t).val : ZMod M) - ((I t).val : ZMod M)) * w t = 0)
      calc M * badY.card
          ≤ ∑ q' ∈ Tcomp.filter (fun q' => q'.2.1 = J ∧ q' ≠ (I, J, K)),
              M * (Finset.univ.filter fun w : Fin N → ZMod M =>
                ∑ t : Fin N, (((q'.1 t).val : ZMod M) - ((I t).val : ZMod M)) * w t = 0).card := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left M hsub
        _ = ∑ _q' ∈ Tcomp.filter (fun q' => q'.2.1 = J ∧ q' ≠ (I, J, K)),
              Fintype.card (Fin N → ZMod M) := by
            refine Finset.sum_congr rfl fun q' hq' => ?_
            simp only [Finset.mem_filter] at hq'
            have hIne : q'.1 ≠ I := by
              intro hIeq
              apply hq'.2.2
              have hKeq : q'.2.2 = K := funext fun t => Fin.ext (by
                have h1 := (Finset.mem_filter.mp hq'.1).2 t
                have h2 := hq_comp t
                dsimp only at h2
                rw [hIeq, hq'.2.1] at h1; omega)
              exact Prod.ext hIeq (Prod.ext hq'.2.1 hKeq)
            obtain ⟨t₀, ht₀⟩ : ∃ t₀, q'.1 t₀ ≠ I t₀ := Function.ne_iff.mp hIne
            exact mul_card_dot_eq_zero_zmod _ t₀ (isUnit_sub_fin3_zmod ht₀)
        _ ≤ DY * Fintype.card (Fin N → ZMod M) := by
            rw [Finset.sum_const, smul_eq_mul]
            have hle : (Tcomp.filter fun q' => q'.2.1 = J ∧ q' ≠ (I, J, K)).card ≤ degY J :=
              Finset.card_le_card fun q' hq' =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq').1, (Finset.mem_filter.mp hq').2.1⟩
            rw [hdegY_eq J (Finset.mem_product.mp hq_mem.2).1] at hle
            exact Nat.mul_le_mul_right _ hle
    have hbadZ : M * badZ.card ≤ DZ * Fintype.card (Fin N → ZMod M) := by
      have hsub := Finset.card_biUnion_le (s := Tcomp.filter fun q' => q'.2.2 = K ∧ q' ≠ (I, J, K))
        (t := fun q' => Finset.univ.filter fun w : Fin N → ZMod M =>
          ∑ t : Fin N, (((q'.1 t).val : ZMod M) - ((I t).val : ZMod M)) * w t = 0)
      calc M * badZ.card
          ≤ ∑ q' ∈ Tcomp.filter (fun q' => q'.2.2 = K ∧ q' ≠ (I, J, K)),
              M * (Finset.univ.filter fun w : Fin N → ZMod M =>
                ∑ t : Fin N, (((q'.1 t).val : ZMod M) - ((I t).val : ZMod M)) * w t = 0).card := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left M hsub
        _ = ∑ _q' ∈ Tcomp.filter (fun q' => q'.2.2 = K ∧ q' ≠ (I, J, K)),
              Fintype.card (Fin N → ZMod M) := by
            refine Finset.sum_congr rfl fun q' hq' => ?_
            simp only [Finset.mem_filter] at hq'
            have hIne : q'.1 ≠ I := by
              intro hIeq
              apply hq'.2.2
              have hJeq : q'.2.1 = J := funext fun t => Fin.ext (by
                have h1 := (Finset.mem_filter.mp hq'.1).2 t
                have h2 := hq_comp t
                dsimp only at h2
                rw [hIeq, hq'.2.1] at h1; omega)
              exact Prod.ext hIeq (Prod.ext hJeq hq'.2.1)
            obtain ⟨t₀, ht₀⟩ : ∃ t₀, q'.1 t₀ ≠ I t₀ := Function.ne_iff.mp hIne
            exact mul_card_dot_eq_zero_zmod _ t₀ (isUnit_sub_fin3_zmod ht₀)
        _ ≤ DZ * Fintype.card (Fin N → ZMod M) := by
            rw [Finset.sum_const, smul_eq_mul]
            have hle : (Tcomp.filter fun q' => q'.2.2 = K ∧ q' ≠ (I, J, K)).card ≤ degZ K :=
              Finset.card_le_card fun q' hq' =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq').1, (Finset.mem_filter.mp hq').2.1⟩
            rw [hdegZ_eq K (Finset.mem_product.mp hq_mem.2).2] at hle
            exact Nat.mul_le_mul_right _ hle
    have hbad_tot : (badX ∪ badY ∪ badZ).card ≤ badX.card + badY.card + badZ.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hcard_goodW : Fintype.card (Fin N → ZMod M) ≤ goodW.card + (badX ∪ badY ∪ badZ).card := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin N → ZMod M))
        (badX ∪ badY ∪ badZ)
      rw [Finset.univ_inter, Finset.card_univ] at this
      exact this.ge
    have hM_eq : M = 4 * Dmax + 1 := rfl
    have hsumD : DX + DY + DZ ≤ 3 * Dmax := by
      have : DX ≤ Dmax := le_max_left _ _
      have : DY ≤ Dmax := (le_max_left _ _).trans (le_max_right _ _)
      have : DZ ≤ Dmax := (le_max_right _ _).trans (le_max_right _ _)
      omega
    have hmul_bad : M * (badX ∪ badY ∪ badZ).card ≤ 3 * Dmax * Fintype.card (Fin N → ZMod M) := by
      have h1 := Nat.mul_le_mul_left M hbad_tot
      rw [Nat.mul_add, Nat.mul_add] at h1
      have h2 := Nat.mul_le_mul_right (Fintype.card (Fin N → ZMod M)) hsumD
      have h3 : DX * Fintype.card (Fin N → ZMod M) + DY * Fintype.card (Fin N → ZMod M) +
          DZ * Fintype.card (Fin N → ZMod M) = (DX + DY + DZ) * Fintype.card (Fin N → ZMod M) := by
        ring
      omega
    have hmul_good : (Dmax + 1) * Fintype.card (Fin N → ZMod M) ≤ M * goodW.card := by
      have h1 := Nat.mul_le_mul_left M hcard_goodW
      rw [Nat.mul_add] at h1
      have h2 : M * Fintype.card (Fin N → ZMod M) =
          (Dmax + 1) * Fintype.card (Fin N → ZMod M) +
            3 * Dmax * Fintype.card (Fin N → ZMod M) := by
        rw [← Nat.add_mul]
        exact congrArg (· * Fintype.card (Fin N → ZMod M)) (by omega)
      omega
    exact hmul_good.trans (Nat.mul_le_mul_left M hgoodW_le)
  -- Double-count `(p, q)` over all `p` and `q ∈ Tcomp` with `IsGood p q` to pick a good key `p₀`.
  have hsum_all : B.card * Tcomp.card * (Dmax + 1) * Fintype.card (Fin N → ZMod M) ≤
      M * ∑ p : (ZMod M × ZMod M) × (Fin N → ZMod M), (Tcomp.filter (IsGood p)).card := by
    have hswap : ∑ p : (ZMod M × ZMod M) × (Fin N → ZMod M), (Tcomp.filter (IsGood p)).card =
        ∑ q ∈ Tcomp, (Finset.univ.filter fun p => IsGood p q).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hper_q : ∀ q ∈ Tcomp, B.card * ((Dmax + 1) * Fintype.card (Fin N → ZMod M)) ≤
        M * (Finset.univ.filter fun p => IsGood p q).card := by
      intro q hq
      let fib (b : ℕ) : Finset ((ZMod M × ZMod M) × (Fin N → ZMod M)) :=
        Finset.univ.filter fun p =>
          hX p.1.1 p.2 q.1 = (b : ZMod M) ∧ hY p.1.2 p.2 q.2.1 = (b : ZMod M) ∧
          (∀ q' ∈ Tcomp, q'.1 = q.1 → q' ≠ q → hY p.1.2 p.2 q'.2.1 ≠ (b : ZMod M)) ∧
          (∀ q' ∈ Tcomp, q'.2.1 = q.2.1 → q' ≠ q → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M)) ∧
          (∀ q' ∈ Tcomp, q'.2.2 = q.2.2 → q' ≠ q → hX p.1.1 p.2 q'.1 ≠ (b : ZMod M))
      have hdisj : (B : Set ℕ).PairwiseDisjoint fib := by
        intro b₁ hb₁ b₂ hb₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have heqZ : (b₁ : ZMod M) = (b₂ : ZMod M) := hp1.1.symm.trans hp2.1
        have hlt1 : b₁ < M := lt_trans (Finset.mem_range.mp (hBsub hb₁)) (by omega)
        have hlt2 : b₂ < M := lt_trans (Finset.mem_range.mp (hBsub hb₂)) (by omega)
        have hval := congrArg ZMod.val heqZ
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt2] at hval
        exact hne hval
      have hsub_u : B.biUnion fib ⊆ Finset.univ.filter fun p => IsGood p q := by
        intro p hp
        obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp hp
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hpb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, hpb⟩
      calc B.card * ((Dmax + 1) * Fintype.card (Fin N → ZMod M))
          = ∑ _b ∈ B, (Dmax + 1) * Fintype.card (Fin N → ZMod M) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ B, M * (fib b).card := Finset.sum_le_sum fun b hb => hcount_per_qb q hq b hb
        _ = M * ∑ b ∈ B, (fib b).card := (Finset.mul_sum _ _ _).symm
        _ = M * (B.biUnion fib).card := by rw [Finset.card_biUnion hdisj]
        _ ≤ M * (Finset.univ.filter fun p => IsGood p q).card :=
            Nat.mul_le_mul_left M (Finset.card_le_card hsub_u)
    calc B.card * Tcomp.card * (Dmax + 1) * Fintype.card (Fin N → ZMod M)
        = ∑ _q ∈ Tcomp, B.card * ((Dmax + 1) * Fintype.card (Fin N → ZMod M)) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ q ∈ Tcomp, M * (Finset.univ.filter fun p => IsGood p q).card :=
          Finset.sum_le_sum hper_q
  -- Averaging: pick `p₀` maximizing `(Tcomp.filter (IsGood p₀)).card`.
  have hne_keys : (Finset.univ : Finset ((ZMod M × ZMod M) × (Fin N → ZMod M))).Nonempty :=
    ⟨((0, 0), fun _ => 0), Finset.mem_univ _⟩
  obtain ⟨p₀, -, hp₀_max⟩ := Finset.exists_max_image _
    (fun p : (ZMod M × ZMod M) × (Fin N → ZMod M) => (Tcomp.filter (IsGood p)).card) hne_keys
  set G := Tcomp.filter (IsGood p₀)
  set m := G.card
  have hkey_card : (Finset.univ : Finset ((ZMod M × ZMod M) × (Fin N → ZMod M))).card =
      M * M * Fintype.card (Fin N → ZMod M) := by
    simp [Finset.card_univ, Fintype.card_prod, ZMod.card]
  have hm_nat : B.card * Tcomp.card * (Dmax + 1) ≤ M * M * M * m := by
    have hsum_le : ∑ p : (ZMod M × ZMod M) × (Fin N → ZMod M), (Tcomp.filter (IsGood p)).card ≤
        M * M * Fintype.card (Fin N → ZMod M) * m := by
      calc ∑ p : (ZMod M × ZMod M) × (Fin N → ZMod M), (Tcomp.filter (IsGood p)).card
          ≤ ∑ _p : (ZMod M × ZMod M) × (Fin N → ZMod M), m :=
            Finset.sum_le_sum fun p hp => hp₀_max p hp
        _ = M * M * Fintype.card (Fin N → ZMod M) * m := by
            rw [Finset.sum_const, hkey_card, smul_eq_mul]
    have hcomb := hsum_all.trans (Nat.mul_le_mul_left M hsum_le)
    have hposF : 0 < Fintype.card (Fin N → ZMod M) := by
      rw [Fintype.card_pi]; exact Finset.prod_pos fun _ _ => by rw [ZMod.card]; omega
    refine Nat.le_of_mul_le_mul_right ?_ hposF
    calc B.card * Tcomp.card * (Dmax + 1) * Fintype.card (Fin N → ZMod M)
        ≤ M * (M * M * Fintype.card (Fin N → ZMod M) * m) := hcomb
      _ = M * M * M * m * Fintype.card (Fin N → ZMod M) := by ring
  -- Convert `hm_nat` into the real Behrend lower bound on `m` and package `G`.
  have hmin_nat : min SX.card (min SY.card SZ.card) * Dmax ≤ Tcomp.card := by
    rcases le_total DX (max DY DZ) with h1 | h1
    · rw [show Dmax = max DY DZ from max_eq_right h1]
      rcases le_total DY DZ with h2 | h2
      · rw [max_eq_right h2, hT_eq_Z]
        exact Nat.mul_le_mul_right DZ ((min_le_right _ _).trans (min_le_right _ _))
      · rw [max_eq_left h2, hT_eq_Y]
        exact Nat.mul_le_mul_right DY ((min_le_right _ _).trans (min_le_left _ _))
    · rw [show Dmax = DX from max_eq_left h1, hT_eq_X]
      exact Nat.mul_le_mul_right DX (min_le_left _ _)
  have hm_real :
      (1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) *
        (min SX.card (min SY.card SZ.card) : ℝ) ≤ G.card := by
    simpa only [Nat.cast_min] using
      cw_laser_behrend_calc hDmax_pos hDmax_le_6 rfl hBcard hmin_nat hm_nat
  refine ⟨G, ?_, hm_real, ?_⟩
  · intro g hg
    have hT := (Finset.mem_filter.mp hg).1
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hT).1
    have hmem2 := Finset.mem_product.mp hmem.2
    exact ⟨hmem.1, hmem2.1, hmem2.2, (Finset.mem_filter.mp hT).2⟩
  · intro g₁ hg₁ g₂ hg₂ g₃ hg₃ hcomp123
    have hq123 : (g₁.1, g₂.2.1, g₃.2.2) ∈ Tcomp := by
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).1
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg₂).1).1
      have h3 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg₃).1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1,
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h2.2).1, (Finset.mem_product.mp h3.2).2⟩⟩,
        hcomp123⟩
    obtain ⟨b₁, hb₁, hb₁X, hb₁Y, hb₁_nX, hb₁_nY, hb₁_nZ⟩ := (Finset.mem_filter.mp hg₁).2
    obtain ⟨b₂, hb₂, hb₂X, hb₂Y, hb₂_nX, hb₂_nY, hb₂_nZ⟩ := (Finset.mem_filter.mp hg₂).2
    obtain ⟨b₃, hb₃, hb₃X, hb₃Y, hb₃_nX, hb₃_nY, hb₃_nZ⟩ := (Finset.mem_filter.mp hg₃).2
    have hb₃Z : hZ p₀.1.1 p₀.1.2 p₀.2 g₃.2.2 = (b₃ : ZMod M) := by
      have h3c := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₃).1).2
      have h := hcompat_hash p₀.1.1 p₀.1.2 p₀.2 _ _ _ h3c
      rw [hb₃X, hb₃Y] at h
      have h2eq : (u2 : ZMod M) * (b₃ : ZMod M) =
          (u2 : ZMod M) * hZ p₀.1.1 p₀.1.2 p₀.2 g₃.2.2 := by
        rw [hu2]; linear_combination h
      exact (u2.isUnit.mul_left_cancel h2eq).symm
    have hap := hcompat_hash p₀.1.1 p₀.1.2 p₀.2 _ _ _ hcomp123
    rw [hb₁X, hb₂Y, hb₃Z] at hap
    obtain ⟨rfl, rfl⟩ := hB_no_ap b₁ hb₁ b₃ hb₃ b₂ hb₂ hap
    have h123_eq1 : (g₁.1, g₂.2.1, g₃.2.2) = g₁ := by
      by_contra hne
      exact hb₁_nX _ hq123 rfl hne hb₂Y
    have hJeq : g₂.2.1 = g₁.2.1 := congrArg (fun q => q.2.1) h123_eq1
    have hKeq : g₃.2.2 = g₁.2.2 := congrArg (fun q => q.2.2) h123_eq1
    have hg12 : g₁ = g₂ := by
      by_contra hne
      exact hb₂_nY g₁ (Finset.mem_filter.mp hg₁).1 hJeq.symm hne hb₁X
    have hg13 : g₁ = g₃ := by
      by_contra hne
      exact hb₃_nZ g₁ (Finset.mem_filter.mp hg₁).1 hKeq.symm hne hb₁X
    exact ⟨hg12, hg12.symm.trans hg13⟩

/-- First-power Behrend / Salem–Spencer laser method on `tpow N (cwTensor K q)`:
for any `q ≥ 1`, `N ≥ 1`, and counts `n₁ + n₂ + n₃ + d₁ + d₂ + d₃ = N`, `tpow N (cwTensor K q)`
restricts to `m` independent copies of `mm (q ^ n₁) (q ^ n₂) (q ^ n₃)` with
`m ≥ (1 / 50) * exp (-4 * √(log (2 * 6 ^ N))) * min (|S_X|, |S_Y|, |S_Z|)`. -/
private theorem cw_laser_isRestriction {K : Type*} [CommRing K] [Nontrivial K]
    {q N n₁ n₂ n₃ d₁ d₂ d₃ : ℕ} (hq : 1 ≤ q)
    (hsum : n₁ + n₂ + n₃ + d₁ + d₂ + d₃ = N) :
    ∃ m : ℕ,
      (1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) *
        (min ((tripleSet N (n₃ + d₂ + d₃) (n₁ + n₂) d₁).card)
          (min ((tripleSet N (n₁ + d₁ + d₃) (n₂ + n₃) d₂).card)
               ((tripleSet N (n₂ + d₁ + d₂) (n₁ + n₃) d₃).card)) : ℝ) ≤ m ∧
      IsRestriction
        (Tensor.dsum fun _ : Fin m =>
          (Tensor.mm (q ^ n₁) (q ^ n₂) (q ^ n₃) : Tensor K _ _ _))
        (Tensor.tpow N (cwTensor K q)) := by
  classical
  obtain ⟨G, hG_mem, hm_real, hG_uniq⟩ := cw_laser_good_subset hsum
  set m := G.card
  refine ⟨m, hm_real, ?_⟩
  let eG : Fin m ≃ {q // q ∈ G} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let dig1 : Fin (q ^ n₁) ≃ (Fin n₁ → Fin q) := (Fintype.equivFinOfCardEq (by simp)).symm
  let dig2 : Fin (q ^ n₂) ≃ (Fin n₂ → Fin q) := (Fintype.equivFinOfCardEq (by simp)).symm
  let dig3 : Fin (q ^ n₃) ≃ (Fin n₃ → Fin q) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hg_counts : ∀ g : {q // q ∈ G},
      Fintype.card {t : Fin N // g.1.1 t = 1 ∧ g.1.2.1 t = 0 ∧ g.1.2.2 t = 1} = n₁ ∧
      Fintype.card {t : Fin N // g.1.1 t = 1 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 0} = n₂ ∧
      Fintype.card {t : Fin N // g.1.1 t = 0 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 1} = n₃ := by
    intro ⟨⟨I, J, K⟩, hg⟩
    obtain ⟨hI, hJ, hK, hcomp⟩ := hG_mem (I, J, K) hg
    have hc := cw_compatible_counts hI hJ hK hcomp
    simp only [Fintype.card_subtype]
    exact hc
  let e101 (g : {q // q ∈ G}) :
      {t : Fin N // g.1.1 t = 1 ∧ g.1.2.1 t = 0 ∧ g.1.2.2 t = 1} ≃ Fin n₁ :=
    Fintype.equivFinOfCardEq (hg_counts g).1
  let e110 (g : {q // q ∈ G}) :
      {t : Fin N // g.1.1 t = 1 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 0} ≃ Fin n₂ :=
    Fintype.equivFinOfCardEq (hg_counts g).2.1
  let e011 (g : {q // q ∈ G}) :
      {t : Fin N // g.1.1 t = 0 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 1} ≃ Fin n₃ :=
    Fintype.equivFinOfCardEq (hg_counts g).2.2
  let shiftQ (a : Fin q) : Fin (q + 2) := ⟨a.val + 1, by omega⟩
  let embX (g : {q // q ∈ G}) (p : Fin (q ^ n₁) × Fin (q ^ n₂)) (t : Fin N) : Fin (q + 2) :=
    if h1 : g.1.1 t = 1 ∧ g.1.2.1 t = 0 ∧ g.1.2.2 t = 1 then
      shiftQ (dig1 p.1 (e101 g ⟨t, h1⟩))
    else if h2 : g.1.1 t = 1 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 0 then
      shiftQ (dig2 p.2 (e110 g ⟨t, h2⟩))
    else if g.1.1 t = 2 then ⟨q + 1, by omega⟩ else ⟨0, by omega⟩
  let embY (g : {q // q ∈ G}) (p : Fin (q ^ n₂) × Fin (q ^ n₃)) (t : Fin N) : Fin (q + 2) :=
    if h2 : g.1.1 t = 1 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 0 then
      shiftQ (dig2 p.1 (e110 g ⟨t, h2⟩))
    else if h3 : g.1.1 t = 0 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 1 then
      shiftQ (dig3 p.2 (e011 g ⟨t, h3⟩))
    else if g.1.2.1 t = 2 then ⟨q + 1, by omega⟩ else ⟨0, by omega⟩
  let embZ (g : {q // q ∈ G}) (p : Fin (q ^ n₁) × Fin (q ^ n₃)) (t : Fin N) : Fin (q + 2) :=
    if h1 : g.1.1 t = 1 ∧ g.1.2.1 t = 0 ∧ g.1.2.2 t = 1 then
      shiftQ (dig1 p.1 (e101 g ⟨t, h1⟩))
    else if h3 : g.1.1 t = 0 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 1 then
      shiftQ (dig3 p.2 (e011 g ⟨t, h3⟩))
    else if g.1.2.2 t = 2 then ⟨q + 1, by omega⟩ else ⟨0, by omega⟩
  have hfin3_sum2 : ∀ a b c : Fin 3, a.val + b.val + c.val = 2 →
      (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) := by
    decide
  have hcwBlk_shiftQ : ∀ a : Fin q, cwBlk (shiftQ a) = 1 := fun a => by
    simp only [cwBlk_apply, shiftQ]
    rw [ite_eq_right (by omega : ¬ (a.val + 1 = 0)), ite_eq_left (by omega : a.val + 1 ≤ q)]
  have hcwBlk_last : cwBlk (⟨q + 1, by omega⟩ : Fin (q + 2)) = 2 := by
    simp only [cwBlk_apply]
    rw [ite_eq_right (by omega : ¬ (q + 1 = 0)), ite_eq_right (by omega : ¬ (q + 1 ≤ q))]
  have hcwBlk_zero : cwBlk (⟨0, by omega⟩ : Fin (q + 2)) = 0 := by
    simp [cwBlk_apply]
  have hblkX : ∀ g p t, cwBlk (embX g p t) = g.1.1 t := by
    intro g p t
    have hcomp := (hG_mem g.1 g.2).2.2.2 t
    dsimp only [embX]
    split_ifs with h1 h2 h3
    · rw [hcwBlk_shiftQ, h1.1]
    · rw [hcwBlk_shiftQ, h2.1]
    · rw [hcwBlk_last, h3]
    · rw [hcwBlk_zero]
      rcases hfin3_sum2 _ _ _ hcomp with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩ |
        ⟨hx, _, _⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
      · exact hx.symm
      · exact hx.symm
      · exact absurd hx h3
      · exact hx.symm
      · exact absurd ⟨hx, hy, hz⟩ h1
      · exact absurd ⟨hx, hy, hz⟩ h2
  have hblkY : ∀ g p t, cwBlk (embY g p t) = g.1.2.1 t := by
    intro g p t
    have hcomp := (hG_mem g.1 g.2).2.2.2 t
    dsimp only [embY]
    split_ifs with h2 h3 h4
    · rw [hcwBlk_shiftQ, h2.2.1]
    · rw [hcwBlk_shiftQ, h3.2.1]
    · rw [hcwBlk_last, h4]
    · rw [hcwBlk_zero]
      rcases hfin3_sum2 _ _ _ hcomp with ⟨_, hy, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩ |
        ⟨hx, hy, hz⟩ | ⟨_, hy, _⟩ | ⟨hx, hy, hz⟩
      · exact hy.symm
      · exact absurd hy h4
      · exact hy.symm
      · exact absurd ⟨hx, hy, hz⟩ h3
      · exact hy.symm
      · exact absurd ⟨hx, hy, hz⟩ h2
  have hblkZ : ∀ g p t, cwBlk (embZ g p t) = g.1.2.2 t := by
    intro g p t
    have hcomp := (hG_mem g.1 g.2).2.2.2 t
    dsimp only [embZ]
    split_ifs with h1 h3 h4
    · rw [hcwBlk_shiftQ, h1.2.2]
    · rw [hcwBlk_shiftQ, h3.2.2]
    · rw [hcwBlk_last, h4]
    · rw [hcwBlk_zero]
      rcases hfin3_sum2 _ _ _ hcomp with ⟨_, _, hz⟩ | ⟨_, _, hz⟩ | ⟨_, _, hz⟩ |
        ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, _, hz⟩
      · exact absurd hz h4
      · exact hz.symm
      · exact hz.symm
      · exact absurd ⟨hx, hy, hz⟩ h3
      · exact absurd ⟨hx, hy, hz⟩ h1
      · exact hz.symm
  let fX : Fin m × (Fin (q ^ n₁) × Fin (q ^ n₂)) → (Fin N → Fin (q + 2)) :=
    fun x => embX (eG x.1) x.2
  let fY : Fin m × (Fin (q ^ n₂) × Fin (q ^ n₃)) → (Fin N → Fin (q + 2)) :=
    fun y => embY (eG y.1) y.2
  let fZ : Fin m × (Fin (q ^ n₁) × Fin (q ^ n₃)) → (Fin N → Fin (q + 2)) :=
    fun z => embZ (eG z.1) z.2
  refine ⟨Tensor.incl fX, Tensor.incl fY, (Tensor.incl fZ).transpose, ?_⟩
  funext ⟨r₁, i, j⟩ ⟨r₂, j', k⟩ ⟨r₃, i', k'⟩
  rw [restrict_incl_cw]
  simp only [Tensor.tpow, Tensor.tprodPi_apply, Tensor.dsum_apply, Tensor.mm_apply, fX, fY, fZ]
  by_cases hrr : r₁ = r₂ ∧ r₂ = r₃
  · rcases hrr with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    set g := eG r₁
    have hcomp := (hG_mem g.1 g.2).2.2.2
    by_cases hijk : i = i' ∧ j = j' ∧ k = k'
    · rcases hijk with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
      refine Finset.prod_eq_one fun t _ => ?_
      have ht := hcomp t
      rcases hfin3_sum2 _ _ _ ht with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
        ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
      · simp [cwTensor_apply, embX, embY, embZ, hx, hy, hz]
      · simp [cwTensor_apply, embX, embY, embZ, hx, hy, hz]
      · simp [cwTensor_apply, embX, embY, embZ, hx, hy, hz]
      · have h011 : g.1.1 t = 0 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 1 := ⟨hx, hy, hz⟩
        have hY : embY g (j, k) t = shiftQ (dig3 k (e011 g ⟨t, h011⟩)) := by
          simp [embY, hx, hy, hz]
        have hZ : embZ g (i, k) t = shiftQ (dig3 k (e011 g ⟨t, h011⟩)) := by
          simp [embZ, hx, hy, hz]
        have hX : embX g (i, j) t = ⟨0, by omega⟩ := by simp [embX, hx, hy, hz]
        rw [hX, hY, hZ, cwTensor_apply]; dsimp only [shiftQ]
        exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩))))
      · have h101 : g.1.1 t = 1 ∧ g.1.2.1 t = 0 ∧ g.1.2.2 t = 1 := ⟨hx, hy, hz⟩
        have hX : embX g (i, j) t = shiftQ (dig1 i (e101 g ⟨t, h101⟩)) := by
          simp [embX, hx, hy, hz]
        have hZ : embZ g (i, k) t = shiftQ (dig1 i (e101 g ⟨t, h101⟩)) := by
          simp [embZ, hx, hy, hz]
        have hY : embY g (j, k) t = ⟨0, by omega⟩ := by simp [embY, hx, hy, hz]
        rw [hX, hY, hZ, cwTensor_apply]; dsimp only [shiftQ]
        exact ite_eq_left
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, rfl⟩)))))
      · have h110 : g.1.1 t = 1 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 0 := ⟨hx, hy, hz⟩
        have hX : embX g (i, j) t = shiftQ (dig2 j (e110 g ⟨t, h110⟩)) := by
          simp [embX, hx, hy, hz]
        have hY : embY g (j, k) t = shiftQ (dig2 j (e110 g ⟨t, h110⟩)) := by
          simp [embY, hx, hy, hz]
        have hZ : embZ g (i, k) t = ⟨0, by omega⟩ := by simp [embZ, hx, hy, hz]
        rw [hX, hY, hZ, cwTensor_apply]; dsimp only [shiftQ]
        exact ite_eq_left
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega, rfl⟩)))))
    · rw [ite_eq_right hijk]
      have hne_coord : ∃ t : Fin N, cwTensor K q (embX g (i, j) t) (embY g (j', k) t)
          (embZ g (i', k') t) = 0 := by
        by_cases hi : i = i'
        · by_cases hj : j = j'
          · have hk : k ≠ k' := fun h => hijk ⟨hi, hj, h⟩
            obtain ⟨idx, hidx⟩ : ∃ idx : Fin n₃, dig3 k idx ≠ dig3 k' idx :=
              Function.ne_iff.mp (fun h => hk (dig3.injective h))
            set t := ((e011 g).symm idx).1
            have ht : g.1.1 t = 0 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 1 := ((e011 g).symm idx).2
            refine ⟨t, ?_⟩
            have hneq : shiftQ (dig3 k idx) ≠ shiftQ (dig3 k' idx) := fun h =>
              hidx (Fin.ext (by simp [shiftQ, Fin.ext_iff] at h; omega))
            have heq_idx : e011 g ⟨t, ht⟩ = idx := (e011 g).apply_symm_apply idx
            have hX : embX g (i, j) t = ⟨0, by omega⟩ := by simp [embX, ht.1]
            have hY : embY g (j', k) t = shiftQ (dig3 k idx) := by
              simp [embY, ht.1, ht.2.1, ht.2.2, heq_idx]
            have hZ : embZ g (i', k') t = shiftQ (dig3 k' idx) := by
              simp [embZ, ht.1, ht.2.1, ht.2.2, heq_idx]
            rw [hX, hY, hZ, cwTensor_apply]
            refine ite_eq_right ?_
            intro hc
            rcases hc with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, _, _⟩ | ⟨_, _, _, h1⟩ |
              ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
            · dsimp [shiftQ] at h1; omega
            · dsimp [shiftQ] at h2; omega
            · omega
            · exact hneq h1
            · dsimp [shiftQ] at h1; omega
            · dsimp [shiftQ] at h1; omega
          · obtain ⟨idx, hidx⟩ : ∃ idx : Fin n₂, dig2 j idx ≠ dig2 j' idx :=
              Function.ne_iff.mp (fun h => hj (dig2.injective h))
            set t := ((e110 g).symm idx).1
            have ht : g.1.1 t = 1 ∧ g.1.2.1 t = 1 ∧ g.1.2.2 t = 0 := ((e110 g).symm idx).2
            refine ⟨t, ?_⟩
            have hneq : shiftQ (dig2 j idx) ≠ shiftQ (dig2 j' idx) := fun h =>
              hidx (Fin.ext (by simp [shiftQ, Fin.ext_iff] at h; omega))
            have heq_idx : e110 g ⟨t, ht⟩ = idx := (e110 g).apply_symm_apply idx
            have hX : embX g (i, j) t = shiftQ (dig2 j idx) := by
              simp [embX, ht.1, ht.2.1, ht.2.2, heq_idx]
            have hY : embY g (j', k) t = shiftQ (dig2 j' idx) := by
              simp [embY, ht.1, ht.2.1, ht.2.2, heq_idx]
            have hZ : embZ g (i', k') t = ⟨0, by omega⟩ := by simp [embZ, ht.2.2]
            rw [hX, hY, hZ, cwTensor_apply]
            refine ite_eq_right ?_
            intro hc
            rcases hc with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _, _⟩ |
              ⟨h1, _, _, _⟩ | ⟨_, _, _, h1⟩
            · dsimp [shiftQ] at h1; omega
            · dsimp [shiftQ] at h1; omega
            · dsimp [shiftQ] at h1; omega
            · dsimp [shiftQ] at h1; omega
            · dsimp [shiftQ] at h1; omega
            · exact hneq h1
        · obtain ⟨idx, hidx⟩ : ∃ idx : Fin n₁, dig1 i idx ≠ dig1 i' idx :=
            Function.ne_iff.mp (fun h => hi (dig1.injective h))
          set t := ((e101 g).symm idx).1
          have ht : g.1.1 t = 1 ∧ g.1.2.1 t = 0 ∧ g.1.2.2 t = 1 := ((e101 g).symm idx).2
          refine ⟨t, ?_⟩
          have hneq : shiftQ (dig1 i idx) ≠ shiftQ (dig1 i' idx) := fun h =>
            hidx (Fin.ext (by simp [shiftQ, Fin.ext_iff] at h; omega))
          have heq_idx : e101 g ⟨t, ht⟩ = idx := (e101 g).apply_symm_apply idx
          have hX : embX g (i, j) t = shiftQ (dig1 i idx) := by
            simp [embX, ht.1, ht.2.1, ht.2.2, heq_idx]
          have hY : embY g (j', k) t = ⟨0, by omega⟩ := by simp [embY, ht.2.1]
          have hZ : embZ g (i', k') t = shiftQ (dig1 i' idx) := by
            simp [embZ, ht.1, ht.2.1, ht.2.2, heq_idx]
          rw [hX, hY, hZ, cwTensor_apply]
          refine ite_eq_right ?_
          intro hc
          rcases hc with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩ | ⟨h1, _, _, _⟩ |
            ⟨_, _, _, h1⟩ | ⟨h1, _, _, _⟩
          · dsimp [shiftQ] at h1; omega
          · dsimp [shiftQ] at h1; omega
          · dsimp [shiftQ] at h1; omega
          · dsimp [shiftQ] at h1; omega
          · exact hneq h1
          · dsimp [shiftQ] at h1; omega
      obtain ⟨t, ht⟩ := hne_coord
      exact Finset.prod_eq_zero (Finset.mem_univ t) ht
  · rw [ite_eq_right hrr]
    by_contra hprod_ne
    have hall : ∀ t : Fin N, cwTensor K q (embX (eG r₁) (i, j) t)
        (embY (eG r₂) (j', k) t) (embZ (eG r₃) (i', k') t) ≠ 0 := fun t ht =>
      hprod_ne (Finset.prod_eq_zero (Finset.mem_univ t) ht)
    have hcomp123 : ∀ t : Fin N,
        ((eG r₁).1.1 t).val + ((eG r₂).1.2.1 t).val + ((eG r₃).1.2.2 t).val = 2 := fun t => by
      have h := cwBlk_sum_eq_two (hall t)
      rwa [hblkX, hblkY, hblkZ] at h
    obtain ⟨h12, h23⟩ := hG_uniq _ (eG r₁).2 _ (eG r₂).2 _ (eG r₃).2 hcomp123
    exact hrr ⟨eG.injective (Subtype.ext h12), eG.injective (Subtype.ext h23)⟩

/-- Helper: `tpow N (unit R)` is a restriction of `unit (R ^ N)`. -/
private theorem isRestriction_tpow_unit {K : Type*} [CommRing K] (R N : ℕ) :
    IsRestriction (Tensor.tpow N (Tensor.unit R) : Tensor K _ _ _) (Tensor.unit (R ^ N)) := by
  classical
  let e : (Fin N → Fin R) ≃ Fin (R ^ N) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨Tensor.incl e, Tensor.incl e, (Tensor.incl e).transpose, ?_⟩
  funext x y z
  rw [restrict_incl_cw]
  simp only [Tensor.tpow, Tensor.tprodPi_apply, Tensor.unit_apply]
  by_cases hxyz : x = y ∧ y = z
  · rcases hxyz with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right (by intro ⟨h1, h2⟩; exact hxyz ⟨e.injective h1, e.injective h2⟩)]
    have hex : ∃ t : Fin N, ¬ (x t = y t ∧ y t = z t) := by
      by_contra hall
      push Not at hall
      exact hxyz ⟨funext fun t => (hall t).1, funext fun t => (hall t).2⟩
    obtain ⟨t, ht⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    exact ite_eq_right ht

/-- **First-power Coppersmith–Winograd rectangular exponent bound**:
over any field `F` of characteristic zero, for `q ≥ 2`, `g₁, g₂, g₃ > 0`, `t > 0`, and
`c₁, c₂, c₃ ≥ 0` with `t * (g₁ + g₂ + g₃) + c₁ + c₂ + c₃ = 1`, setting
`wᵢ = t * gᵢ`, we have
`rectRankOmega F g₁ g₂ g₃ ≤ (log (q + 2) - min (H_X, H_Y, H_Z)) / (t * log q)`. -/
theorem rectRankOmega_le_cw1 {F : Type*} [Field F] [CharZero F]
    {q : ℕ} {g₁ g₂ g₃ t c₁ c₂ c₃ : ℝ}
    (hq : 2 ≤ q) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) (ht : 0 < t)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hsum : t * g₁ + t * g₂ + t * g₃ + c₁ + c₂ + c₃ = 1) :
    rectRankOmega F g₁ g₂ g₃ ≤
      (Real.log ((q + 2 : ℕ) : ℝ) -
        min (ternEntropy (t * g₃ + c₂ + c₃) (t * g₁ + t * g₂) c₁)
          (min (ternEntropy (t * g₁ + c₁ + c₃) (t * g₂ + t * g₃) c₂)
               (ternEntropy (t * g₂ + c₁ + c₂) (t * g₁ + t * g₃) c₃))) /
      (t * Real.log (q : ℝ)) := by
  set τ : ℝ := rectRankOmega F g₁ g₂ g₃
  set w₁ := t * g₁
  set w₂ := t * g₂
  set w₃ := t * g₃
  set HX := ternEntropy (w₃ + c₂ + c₃) (w₁ + w₂) c₁
  set HY := ternEntropy (w₁ + c₁ + c₃) (w₂ + w₃) c₂
  set HZ := ternEntropy (w₂ + c₁ + c₂) (w₁ + w₃) c₃
  set Hmin := min HX (min HY HZ)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hden : 0 < t * Real.log (q : ℝ) := mul_pos ht hlogq
  rw [le_div_iff₀ hden]
  -- Show `Hmin + τ * t * log q ≤ log (q + 2)` by showing `≤ log (q + 2) + δ` for all `δ > 0`.
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hτ_nn : 0 ≤ τ := by
    have := max_pair_le_rectRankOmega (F := F) hg₁.le hg₂.le hg₃.le
    have : g₁ + g₂ ≤ τ := (le_max_left _ _).trans this
    linarith
  -- For `N ≥ 1`, pick `nᵢ = ⌊wᵢ * N⌋₊`, `d₁ = ⌊c₁ * N⌋₊`, `d₂ = ⌊c₂ * N⌋₊`,
  -- `d₃ = N - n₁ - n₂ - n₃ - d₁ - d₂`.
  let n1 (N : ℕ) : ℕ := ⌊w₁ * N⌋₊
  let n2 (N : ℕ) : ℕ := ⌊w₂ * N⌋₊
  let n3 (N : ℕ) : ℕ := ⌊w₃ * N⌋₊
  let d1 (N : ℕ) : ℕ := ⌊c₁ * N⌋₊
  let d2 (N : ℕ) : ℕ := ⌊c₂ * N⌋₊
  have hsum5_le : ∀ N : ℕ, n1 N + n2 N + n3 N + d1 N + d2 N ≤ N := fun N => by
    have hR : ((n1 N + n2 N + n3 N + d1 N + d2 N : ℕ) : ℝ) ≤ N := by
      push_cast
      have h1 := Nat.floor_le (show 0 ≤ w₁ * N by positivity)
      have h2 := Nat.floor_le (show 0 ≤ w₂ * N by positivity)
      have h3 := Nat.floor_le (show 0 ≤ w₃ * N by positivity)
      have h4 := Nat.floor_le (show 0 ≤ c₁ * N by positivity)
      have h5 := Nat.floor_le (show 0 ≤ c₂ * N by positivity)
      have h6 : 0 ≤ c₃ * N := by positivity
      linarith [show w₁ * N + w₂ * N + w₃ * N + c₁ * N + c₂ * N + c₃ * N = N by
        rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, hsum, one_mul]]
    exact_mod_cast hR
  let d3 (N : ℕ) : ℕ := N - (n1 N + n2 N + n3 N + d1 N + d2 N)
  -- Ratios converge to `(w₁, w₂, w₃, c₁, c₂, c₃)` as `N → ∞`.
  have hfloor_tend : ∀ r : ℝ, 0 ≤ r →
      Filter.Tendsto (fun N : ℕ => (⌊r * N⌋₊ : ℝ) / N) Filter.atTop (nhds r) := fun r hr => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ => r - 1 / (N : ℝ))
      (h := fun _ => r) ?_ tendsto_const_nhds ?_ ?_
    · simpa [sub_zero] using (tendsto_const_nhds (x := r)).sub tendsto_one_div_atTop_nhds_zero_nat
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hlt : r * N - 1 < (⌊r * N⌋₊ : ℝ) := Nat.sub_one_lt_floor (r * N)
      rw [le_div_iff₀ hN0, sub_mul, one_div_mul_cancel hN0.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ hN0]
      exact Nat.floor_le (by positivity)
  have ht_w1 := hfloor_tend w₁ (by positivity)
  have ht_w2 := hfloor_tend w₂ (by positivity)
  have ht_w3 := hfloor_tend w₃ (by positivity)
  have ht_c1 := hfloor_tend c₁ hc₁
  have ht_c2 := hfloor_tend c₂ hc₂
  have ht_c3 : Filter.Tendsto (fun N : ℕ => (d3 N : ℝ) / N) Filter.atTop (nhds c₃) := by
    have heq : ∀ᶠ N : ℕ in Filter.atTop, (d3 N : ℝ) / N =
        1 - (n1 N : ℝ) / N - (n2 N : ℝ) / N - (n3 N : ℝ) / N - (d1 N : ℝ) / N -
          (d2 N : ℝ) / N := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hsub := hsum5_le N
      have hd3R : (d3 N : ℝ) = (N : ℝ) - n1 N - n2 N - n3 N - d1 N - d2 N := by
        dsimp only [d3]
        rw [Nat.cast_sub hsub]
        push_cast; ring
      rw [hd3R]
      field_simp
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
    have hc3_eq : c₃ = 1 - w₁ - w₂ - w₃ - c₁ - c₂ := by linarith
    rw [hc3_eq]
    exact ((((tendsto_const_nhds.sub ht_w1).sub ht_w2).sub ht_w3).sub ht_c1).sub ht_c2
  -- Ternary entropies at `(nᵢ/N, dᵢ/N)` converge to `HX, HY, HZ`, so their min converges to `Hmin`.
  have ht_HX : Filter.Tendsto (fun N : ℕ => ternEntropy
      (((n3 N + d2 N + d3 N : ℕ) : ℝ) / N) (((n1 N + n2 N : ℕ) : ℝ) / N) ((d1 N : ℝ) / N))
      Filter.atTop (nhds HX) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (((n3 N + d2 N + d3 N : ℕ) : ℝ) / N,
        (((n1 N + n2 N : ℕ) : ℝ) / N, (d1 N : ℝ) / N))) Filter.atTop
        (nhds (w₃ + c₂ + c₃, (w₁ + w₂, c₁))) := by
      refine Filter.Tendsto.prodMk_nhds ?_ (Filter.Tendsto.prodMk_nhds ?_ ht_c1)
      · simpa only [Nat.cast_add, add_div] using (ht_w3.add ht_c2).add ht_c3
      · simpa only [Nat.cast_add, add_div] using ht_w1.add ht_w2
    exact (continuous_ternEntropy.continuousAt.tendsto).comp h1
  have ht_HY : Filter.Tendsto (fun N : ℕ => ternEntropy
      (((n1 N + d1 N + d3 N : ℕ) : ℝ) / N) (((n2 N + n3 N : ℕ) : ℝ) / N) ((d2 N : ℝ) / N))
      Filter.atTop (nhds HY) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (((n1 N + d1 N + d3 N : ℕ) : ℝ) / N,
        (((n2 N + n3 N : ℕ) : ℝ) / N, (d2 N : ℝ) / N))) Filter.atTop
        (nhds (w₁ + c₁ + c₃, (w₂ + w₃, c₂))) := by
      refine Filter.Tendsto.prodMk_nhds ?_ (Filter.Tendsto.prodMk_nhds ?_ ht_c2)
      · simpa only [Nat.cast_add, add_div] using (ht_w1.add ht_c1).add ht_c3
      · simpa only [Nat.cast_add, add_div] using ht_w2.add ht_w3
    exact (continuous_ternEntropy.continuousAt.tendsto).comp h1
  have ht_HZ : Filter.Tendsto (fun N : ℕ => ternEntropy
      (((n2 N + d1 N + d2 N : ℕ) : ℝ) / N) (((n1 N + n3 N : ℕ) : ℝ) / N) ((d3 N : ℝ) / N))
      Filter.atTop (nhds HZ) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (((n2 N + d1 N + d2 N : ℕ) : ℝ) / N,
        (((n1 N + n3 N : ℕ) : ℝ) / N, (d3 N : ℝ) / N))) Filter.atTop
        (nhds (w₂ + c₁ + c₂, (w₁ + w₃, c₃))) := by
      refine Filter.Tendsto.prodMk_nhds ?_ (Filter.Tendsto.prodMk_nhds ?_ ht_c3)
      · simpa only [Nat.cast_add, add_div] using (ht_w2.add ht_c1).add ht_c2
      · simpa only [Nat.cast_add, add_div] using ht_w1.add ht_w3
    exact (continuous_ternEntropy.continuousAt.tendsto).comp h1
  have ht_Hmin := ht_HX.min (ht_HY.min ht_HZ)
  -- Error term `(log 50 + 4 * √(log (2 * 6^N)) + 2 * log (N + 1) + τ * log q / min(gᵢ)) / N → 0`.
  set gmin := min g₁ (min g₂ g₃)
  have hgmin : 0 < gmin := lt_min hg₁ (lt_min hg₂ hg₃)
  let err (N : ℕ) : ℝ :=
    (Real.log 50 + 4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)) + 2 * Real.log (N + 1 : ℝ) +
      τ * Real.log (q : ℝ) / gmin) / N
  have ht_err : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hconst : Filter.Tendsto (fun N : ℕ =>
        (Real.log 50 + τ * Real.log (q : ℝ) / gmin) / (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_div_atTop_nhds_zero_nat (Real.log 50 + τ * Real.log (q : ℝ) / gmin)
    have hsqrt : Filter.Tendsto (fun N : ℕ =>
        4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)) / (N : ℝ)) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_
        (show Filter.Tendsto (fun N : ℕ => 4 * Real.sqrt 3 / Real.sqrt (N : ℝ))
            Filter.atTop (nhds 0) by
          have h1 : Filter.Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.div_atTop h1)
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hlog : Real.log (2 * (6 : ℝ) ^ N) ≤ 3 * (N : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hl6 : Real.log 6 ≤ 2 := by
          have : (6 : ℝ) ≤ (Real.exp 1) ^ 2 := by
            have he := Real.add_one_le_exp (1 : ℝ)
            have he2 : (2.5 : ℝ) ≤ Real.exp 1 := by
              have h3 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
              simp [Finset.sum_range_succ, Nat.factorial] at h3
              linarith
            nlinarith
          have hle := Real.log_le_log (by norm_num) this
          rw [Real.log_pow, Real.log_exp] at hle
          push_cast at hle
          linarith
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
        nlinarith
      have hsq : Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)) ≤ Real.sqrt 3 * Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt hlog
      have hdiv : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
        rw [div_eq_div_iff hN0.ne' (Real.sqrt_pos.mpr hN0).ne', one_mul, Real.mul_self_sqrt hN0.le]
      calc 4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)) / (N : ℝ)
          ≤ 4 * (Real.sqrt 3 * Real.sqrt (N : ℝ)) / (N : ℝ) := by gcongr
        _ = 4 * Real.sqrt 3 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
        _ = 4 * Real.sqrt 3 / Real.sqrt (N : ℝ) := by rw [hdiv]; ring
    have hlogN : Filter.Tendsto (fun N : ℕ => 2 * Real.log (N + 1 : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun N =>
          div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
            linarith [Nat.cast_nonneg (α := ℝ) N]))) (Nat.cast_nonneg N)) ?_
        (show Filter.Tendsto (fun N : ℕ => 4 / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) by
          have h1 : Filter.Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.div_atTop h1)
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hsq : Real.log (N + 1 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h1 : Real.log (Real.sqrt (N + 1 : ℝ)) ≤ Real.sqrt (N + 1 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
        rw [Real.log_sqrt (by positivity)] at h1
        have h2 : Real.sqrt (N + 1 : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by
          rw [Real.sqrt_le_iff]
          constructor
          · positivity
          · nlinarith [Real.sq_sqrt hN0.le, Real.sqrt_nonneg (N : ℝ)]
        linarith
      have hdiv : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
        rw [div_eq_div_iff hN0.ne' (Real.sqrt_pos.mpr hN0).ne', one_mul, Real.mul_self_sqrt hN0.le]
      calc 2 * Real.log (N + 1 : ℝ) / (N : ℝ)
          ≤ 2 * (2 * Real.sqrt (N : ℝ)) / (N : ℝ) := by gcongr
        _ = 4 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
        _ = 4 / Real.sqrt (N : ℝ) := by rw [hdiv]; ring
    have heq : err = fun N : ℕ =>
        (Real.log 50 + τ * Real.log (q : ℝ) / gmin) / (N : ℝ) +
        4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)) / (N : ℝ) +
        2 * Real.log (N + 1 : ℝ) / (N : ℝ) := by
      ext N; dsimp only [err]; ring
    rw [heq]
    simpa using (hconst.add hsqrt).add hlogN
  -- Pick `N` large enough that `t * N > 1 / gmin`, `H_N > Hmin - δ/2`, and `err N < δ/2`.
  have hev_N : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ N ∧ 1 / gmin < t * (N : ℝ) ∧ Hmin - δ / 2 <
        min (ternEntropy (((n3 N + d2 N + d3 N : ℕ) : ℝ) / N) (((n1 N + n2 N : ℕ) : ℝ) / N)
              ((d1 N : ℝ) / N))
          (min (ternEntropy (((n1 N + d1 N + d3 N : ℕ) : ℝ) / N) (((n2 N + n3 N : ℕ) : ℝ) / N)
                 ((d2 N : ℝ) / N))
               (ternEntropy (((n2 N + d1 N + d2 N : ℕ) : ℝ) / N) (((n1 N + n3 N : ℕ) : ℝ) / N)
                 ((d3 N : ℝ) / N))) ∧
      err N < δ / 2 := by
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, 1 / gmin < t * (N : ℝ) := by
      have htend : Filter.Tendsto (fun N : ℕ => t * (N : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop ht tendsto_natCast_atTop_atTop
      exact htend.eventually (Filter.eventually_gt_atTop (1 / gmin))
    filter_upwards [Filter.eventually_ge_atTop 1, h1,
      ht_Hmin.eventually (lt_mem_nhds (by linarith : Hmin - δ / 2 < Hmin)),
      ht_err.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2))] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN1, hNt, hHN, herrN⟩ := hev_N.exists
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsumN : n1 N + n2 N + n3 N + d1 N + d2 N + d3 N = N := by
    dsimp only [d3]; have := hsum5_le N; omega
  obtain ⟨m, hm_lb, hres⟩ := cw_laser_isRestriction (K := F) (q := q) (by omega) hsumN
  -- Lower bound `min(|SX|, |SY|, |SZ|)` via `exp_ternEntropy_le_card_tripleSet`.
  set HN_min := min (ternEntropy (((n3 N + d2 N + d3 N : ℕ) : ℝ) / N) (((n1 N + n2 N : ℕ) : ℝ) / N)
      ((d1 N : ℝ) / N))
    (min (ternEntropy (((n1 N + d1 N + d3 N : ℕ) : ℝ) / N) (((n2 N + n3 N : ℕ) : ℝ) / N)
        ((d2 N : ℝ) / N))
      (ternEntropy (((n2 N + d1 N + d2 N : ℕ) : ℝ) / N) (((n1 N + n3 N : ℕ) : ℝ) / N)
        ((d3 N : ℝ) / N)))
  have hexp_min : Real.exp ((N : ℝ) * HN_min) ≤
      ((N + 1 : ℝ) ^ 2) *
        (min ((tripleSet N (n3 N + d2 N + d3 N) (n1 N + n2 N) (d1 N)).card)
          (min ((tripleSet N (n1 N + d1 N + d3 N) (n2 N + n3 N) (d2 N)).card)
               ((tripleSet N (n2 N + d1 N + d2 N) (n1 N + n3 N) (d3 N)).card)) : ℝ) := by
    have hX := exp_ternEntropy_le_card_tripleSet hN1 (show (n3 N + d2 N + d3 N) + (n1 N + n2 N) +
      d1 N = N by omega)
    have hY := exp_ternEntropy_le_card_tripleSet hN1 (show (n1 N + d1 N + d3 N) + (n2 N + n3 N) +
      d2 N = N by omega)
    have hZ := exp_ternEntropy_le_card_tripleSet hN1 (show (n2 N + d1 N + d2 N) + (n1 N + n3 N) +
      d3 N = N by omega)
    have hmono : ∀ h : ℝ, HN_min ≤ h → Real.exp ((N : ℝ) * HN_min) ≤ Real.exp ((N : ℝ) * h) :=
      fun _ hh => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hN0.le)
    have hnn : (0 : ℝ) ≤ ((N + 1 : ℝ) ^ 2) := by positivity
    rw [mul_min_of_nonneg _ _ hnn, mul_min_of_nonneg _ _ hnn]
    exact le_min ((hmono _ (min_le_left _ _)).trans hX)
      (le_min ((hmono _ ((min_le_right _ _).trans (min_le_left _ _))).trans hY)
        ((hmono _ ((min_le_right _ _).trans (min_le_right _ _))).trans hZ))
  have hm_pos_real : (0 : ℝ) < m := by
    have hpos_lhs : 0 < (1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) *
        (Real.exp ((N : ℝ) * HN_min) / (N + 1 : ℝ) ^ 2) := by positivity
    have hcard_ge : Real.exp ((N : ℝ) * HN_min) / (N + 1 : ℝ) ^ 2 ≤
        (min ((tripleSet N (n3 N + d2 N + d3 N) (n1 N + n2 N) (d1 N)).card)
          (min ((tripleSet N (n1 N + d1 N + d3 N) (n2 N + n3 N) (d2 N)).card)
               ((tripleSet N (n2 N + d1 N + d2 N) (n1 N + n3 N) (d3 N)).card)) : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact lt_of_lt_of_le hpos_lhs ((mul_le_mul_of_nonneg_left hcard_ge (by positivity)).trans hm_lb)
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hm_pos_real
    exact lt_irrefl 0 hm_pos_real
  -- Apply Schönhage ASI (`rectRankOmega_le_of_isDegen_dsum`) with `D = q ^ (t * N - 1 / gmin)`.
  set eD : ℝ := t * (N : ℝ) - 1 / gmin
  have heD : 0 < eD := by dsimp only [eD]; linarith
  set D : ℝ := (q : ℝ) ^ eD
  have hD1 : 1 < D := Real.one_lt_rpow hq1 heD
  have hdim_le : ∀ {g : ℝ} {n : ℕ}, gmin ≤ g → 0 < g → (t * g * N - 1 : ℝ) < n →
      D ^ g ≤ ((q ^ n : ℕ) : ℝ) := fun {g} {n} hgg hgpos hflt => by
    rw [show D = (q : ℝ) ^ eD from rfl, ← Real.rpow_mul (by positivity), Nat.cast_pow,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    have h1 : 1 ≤ g / gmin := (one_le_div hgmin).mpr hgg
    have h2 : eD * g = t * g * N - g / gmin := by dsimp only [eD]; ring
    linarith
  have hdeg_all : IsDegen (N * 5)
      (Tensor.dsum fun _ : Fin m => (Tensor.mm (q ^ n1 N) (q ^ n2 N) (q ^ n3 N) : Tensor F _ _ _))
      (Tensor.unit ((q + 2) ^ N)) :=
    (hres.trans_isDegen ((isDegen_cwTensor F q).tpow N)).trans_isRestriction
      (isRestriction_tpow_unit (q + 2) N)
  have hasi := rectRankOmega_le_of_isDegen_dsum (F := F) (D := D) (γ₁ := g₁) (γ₂ := g₂) (γ₃ := g₃)
    hm1 (Nat.one_le_pow _ _ (by omega)) hD1 hg₁.le hg₂.le hg₃.le
    (hdim_le (min_le_left _ _) hg₁ (Nat.sub_one_lt_floor (w₁ * N)))
    (hdim_le ((min_le_right _ _).trans (min_le_left _ _)) hg₂ (Nat.sub_one_lt_floor (w₂ * N)))
    (hdim_le ((min_le_right _ _).trans (min_le_right _ _)) hg₃ (Nat.sub_one_lt_floor (w₃ * N)))
    hdeg_all
  -- Take `Real.log` of both sides of `m * D ^ τ ≤ (q + 2) ^ N` and divide by `N`.
  have hlog_asi : Real.log (m : ℝ) + τ * eD * Real.log (q : ℝ) ≤
      (N : ℝ) * Real.log ((q + 2 : ℕ) : ℝ) := by
    have hposL : 0 < (m : ℝ) * D ^ τ := mul_pos hm_pos_real (Real.rpow_pos_of_pos (by linarith) _)
    have h := Real.log_le_log hposL hasi
    rw [Real.log_mul hm_pos_real.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith), show D = (q : ℝ) ^ eD from rfl, Real.log_rpow (by positivity),
      Nat.cast_pow, Real.log_pow] at h
    linarith
  have hlog_m : (N : ℝ) * HN_min - Real.log 50 - 4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)) -
      2 * Real.log (N + 1 : ℝ) ≤ Real.log (m : ℝ) := by
    have hcard_ge : Real.exp ((N : ℝ) * HN_min) / (N + 1 : ℝ) ^ 2 ≤
        (min ((tripleSet N (n3 N + d2 N + d3 N) (n1 N + n2 N) (d1 N)).card)
          (min ((tripleSet N (n1 N + d1 N + d3 N) (n2 N + n3 N) (d2 N)).card)
               ((tripleSet N (n2 N + d1 N + d2 N) (n1 N + n3 N) (d3 N)).card)) : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hm_ge : (1 / 50 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N))) *
        (Real.exp ((N : ℝ) * HN_min) / (N + 1 : ℝ) ^ 2) ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_left hcard_ge (by positivity)).trans hm_lb
    have hlog := Real.log_le_log (by positivity) hm_ge
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      one_div, Real.log_inv, Real.log_div (by positivity) (by positivity),
      Real.log_exp, Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hcomb : (N : ℝ) * (HN_min + τ * (t * Real.log (q : ℝ)) - err N) ≤
      (N : ℝ) * Real.log ((q + 2 : ℕ) : ℝ) := by
    have heqL : (N : ℝ) * (HN_min + τ * (t * Real.log (q : ℝ)) - err N) =
        ((N : ℝ) * HN_min - Real.log 50 - 4 * Real.sqrt (Real.log (2 * (6 : ℝ) ^ N)) -
          2 * Real.log (N + 1 : ℝ)) + τ * eD * Real.log (q : ℝ) := by
      dsimp only [err, eD]
      field_simp
      ring
    linarith
  have hdivN := le_of_mul_le_mul_left hcomb hN0
  linarith

end LaserMethod


end Papers.arxiv_2511_04775
