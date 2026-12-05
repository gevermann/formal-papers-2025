module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MinEntropy
public import Papers.arxiv_2510_17717.MinEntropyChainRule
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Arbitrary-Subset Quantification in `thm:strong_chain_rule_min`

Proves `thm_strong_chain_rule_min_arbitrary_subset_counterexample`: the literal arbitrary-subset
statement of `thm:strong_chain_rule_min` in `main.tex:1197-1203` (quantifying over every subset
`I ⊂ [i - 1]` simultaneously with a spoiling budget of
`O(t · (log log |𝒳| + log log ε⁻¹ + log(t / δ)))` bits) is false for every choice of universal
constants `(C_bits, C_err)`.

The construction uses `t = 2r + 1` coordinates over
`AntiAtom r L = (Fin r → Bool) → ZMod 2 × (Fin L → ZMod 2)`
and the `2 ^ r`-element antichain `I(u) = {2a + u(a) | a ∈ Fin r}`: for every heavy bucket `B`,
subadditivity of Shannon entropy produces an antichain subset `I(u*)` whose control bit `E_{u*}`
has probability in `[1/4, 3/4]` conditioned on `B`, creating a gap
`H̃_∞(W | X_{I(u*)}, B) - H_∞(W | X_{I(u*)}, B) ≥ 1/4`.

## Main results

* `Papers.arxiv_2510_17717.thm_strong_chain_rule_min_arbitrary_subset_counterexample`:
  unconditional disproof of the literal arbitrary-subset version of `thm:strong_chain_rule_min`.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-- Alphabet of the antichain counterexample: indexed by `u : Fin r → Bool`, storing one
`ZMod 2` control bit and one `L`-bit `ZMod 2` vector per antichain subset `I(u) ⊆ Fin (2 * r)`. -/
abbrev AntiAtom (r L : ℕ) : Type :=
  (Fin r → Bool) → ZMod 2 × (Fin L → ZMod 2)

/-- The antichain subset `I(u) ⊆ Fin (2 * r)` picking `2a + u(a)` from each pair `{2a, 2a + 1}`. -/
private def antiSubset {r : ℕ} (u : Fin r → Bool) : Finset (Fin (2 * r + 1)) :=
  Finset.univ.image fun a : Fin r =>
    ⟨2 * a.1 + if u a then 1 else 0, by have := a.2; split_ifs <;> omega⟩

private theorem antiSubset_lt_last {r : ℕ} (u : Fin r → Bool) :
    ∀ j ∈ antiSubset u, j.1 < 2 * r := by
  intro j hj
  rw [antiSubset, Finset.mem_image] at hj
  obtain ⟨a, -, rfl⟩ := hj
  have := a.2
  dsimp only
  split_ifs <;> omega

private def antiIdx {r : ℕ} (u : Fin r → Bool) (a : Fin r) : Fin (2 * r) :=
  ⟨2 * a.1 + if u a then 1 else 0, by have := a.2; split_ifs <;> omega⟩

private def antiBit {r L : ℕ} (x : Fin (2 * r) → AntiAtom r L) (u : Fin r → Bool) : ZMod 2 :=
  ∑ a : Fin r, (x (antiIdx u a) u).1

private def antiXor {r L : ℕ} (x : Fin (2 * r) → AntiAtom r L) (u : Fin r → Bool) :
    Fin L → ZMod 2 := fun ℓ =>
  ∑ a : Fin r, (x (antiIdx u a) u).2 ℓ

private def antiTuple {r L : ℕ}
    (xR : (Fin (2 * r) → AntiAtom r L) × ((Fin r → Bool) → Fin L → ZMod 2)) :
    Fin (2 * r + 1) → AntiAtom r L := fun j =>
  if h : j.1 < 2 * r then
    xR.1 ⟨j.1, h⟩
  else
    fun u => (0, if antiBit xR.1 u = 1 then antiXor xR.1 u else xR.2 u)

private theorem antiTuple_last {r L : ℕ}
    (xR : (Fin (2 * r) → AntiAtom r L) × ((Fin r → Bool) → Fin L → ZMod 2)) :
    antiTuple xR ⟨2 * r, Nat.lt_succ_self _⟩ =
      fun u => (0, if antiBit xR.1 u = 1 then antiXor xR.1 u else xR.2 u) := by
  dsimp only [antiTuple]; simp

/-- Joint distribution on `Fin (2 * r + 1) → AntiAtom r L` refuting the arbitrary-subset chain
rule. -/
noncomputable def antiDist (r L : ℕ) : PMF (Fin (2 * r + 1) → AntiAtom r L) :=
  (PMF.uniformOfFintype ((Fin (2 * r) → AntiAtom r L) × ((Fin r → Bool) → Fin L → ZMod 2))).map
    antiTuple

private theorem antiBit_uniform {r L : ℕ} (hr : 0 < r) :
    ((PMF.uniformOfFintype (Fin (2 * r) → AntiAtom r L)).map (fun x u => antiBit x u)) =
      PMF.uniformOfFintype ((Fin r → Bool) → ZMod 2) := by
  classical
  let a0 : Fin r := ⟨0, hr⟩
  apply PMF.uniformOfFintype_map_of_shift
  intro c
  let toggle : Equiv.Perm (Fin (2 * r) → AntiAtom r L) :=
    { toFun := fun x j u =>
        if j = antiIdx u a0 then ((x j u).1 + c u, (x j u).2) else x j u
      invFun := fun x j u =>
        if j = antiIdx u a0 then ((x j u).1 - c u, (x j u).2) else x j u
      left_inv := fun x => by
        funext j u; dsimp only; split_ifs <;> [exact Prod.ext (add_sub_cancel_right _ _) rfl; rfl]
      right_inv := fun x => by
        funext j u; dsimp only; split_ifs <;> [exact Prod.ext (sub_add_cancel _ _) rfl; rfl] }
  refine ⟨toggle, fun x => ?_⟩
  funext u
  dsimp only [antiBit, Pi.add_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  have hrest :
      (∑ a ∈ Finset.univ.erase a0, (toggle x (antiIdx u a) u).1) =
        ∑ a ∈ Finset.univ.erase a0, (x (antiIdx u a) u).1 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : antiIdx u a ≠ antiIdx u a0 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [antiIdx, a0] at hv
      have hne0 : a ≠ a0 := Finset.ne_of_mem_erase ha
      apply hne0; apply Fin.ext
      dsimp only [a0]
      split_ifs at hv <;> omega
    dsimp only [toggle]; simp [hne]
  rw [hrest]
  dsimp only [toggle, Equiv.coe_fn_mk]
  simp only [↓reduceIte]
  ring

private theorem antiDist_pair_le_of_false {r L : ℕ} (uStar : Fin r → Bool)
    (xI : antiSubset uStar → AntiAtom r L) (w : AntiAtom r L)
    (hfalse : (∑ a : Fin r,
      (xI ⟨⟨(antiIdx uStar a).1, by have := (antiIdx uStar a).2; omega⟩,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩ uStar).1) ≠ 1) :
    (((antiDist r L).map fun z =>
        (restrictSet (antiSubset uStar) z, z ⟨2 * r, Nat.lt_succ_self _⟩)) (xI, w)).toReal ≤
      (((antiDist r L).map (restrictSet (antiSubset uStar))) xI).toReal *
        (2 : ℝ) ^ (-((2 ^ r * L : ℕ) : ℝ)) := by
  classical
  let pickA (v : Fin r → Bool) (hv : v ≠ uStar) : Fin r :=
    Classical.choose (Function.ne_iff.mp hv)
  let pickCoord (v : Fin r → Bool) (hv : v ≠ uStar) : Fin (2 * r) :=
    antiIdx v (pickA v hv)
  have hpick_notMem (v : Fin r → Bool) (hv : v ≠ uStar) :
      (⟨(pickCoord v hv).1, by have := (pickCoord v hv).2; omega⟩ : Fin (2 * r + 1)) ∉
        antiSubset uStar := by
    intro hmem
    rw [antiSubset, Finset.mem_image] at hmem
    obtain ⟨b, -, hb⟩ := hmem
    have hval : 2 * b.1 + (if uStar b then 1 else 0) =
        2 * (pickA v hv).1 + (if v (pickA v hv) then 1 else 0) := congrArg Fin.val hb
    have hne : v (pickA v hv) ≠ uStar (pickA v hv) := Classical.choose_spec (Function.ne_iff.mp hv)
    have hbeq : b.1 = (pickA v hv).1 := by split_ifs at hval <;> omega
    have hb' : b = pickA v hv := Fin.ext hbeq
    rw [hb'] at hval
    cases hvb : v (pickA v hv) <;> cases hub : uStar (pickA v hv) <;> simp_all
  let shiftXR (c : (Fin r → Bool) → Fin L → ZMod 2) :
      Equiv.Perm ((Fin (2 * r) → AntiAtom r L) × ((Fin r → Bool) → Fin L → ZMod 2)) :=
    { toFun := fun xR =>
        (fun j v =>
          if hv : v ≠ uStar then
            if j = pickCoord v hv then ((xR.1 j v).1, fun ℓ => (xR.1 j v).2 ℓ + c v ℓ)
            else xR.1 j v
          else xR.1 j v,
         fun v ℓ => xR.2 v ℓ + c v ℓ)
      invFun := fun xR =>
        (fun j v =>
          if hv : v ≠ uStar then
            if j = pickCoord v hv then ((xR.1 j v).1, fun ℓ => (xR.1 j v).2 ℓ - c v ℓ)
            else xR.1 j v
          else xR.1 j v,
         fun v ℓ => xR.2 v ℓ - c v ℓ)
      left_inv := fun ⟨x, R⟩ => by
        apply Prod.ext
        · funext j v; dsimp only
          split_ifs
          · exact Prod.ext rfl (funext fun ℓ => add_sub_cancel_right _ _)
          · rfl
          · rfl
        · funext v ℓ; exact add_sub_cancel_right _ _
      right_inv := fun ⟨x, R⟩ => by
        apply Prod.ext
        · funext j v; dsimp only
          split_ifs
          · exact Prod.ext rfl (funext fun ℓ => sub_add_cancel _ _)
          · rfl
          · rfl
        · funext v ℓ; exact sub_add_cancel _ _ }
  have hshift_I (c : (Fin r → Bool) → Fin L → ZMod 2) (xR) :
      restrictSet (antiSubset uStar) (antiTuple (shiftXR c xR)) =
        restrictSet (antiSubset uStar) (antiTuple xR) := by
    funext ⟨j, hj⟩
    have hjlt : j.1 < 2 * r := antiSubset_lt_last uStar j hj
    rw [restrictSet_apply, restrictSet_apply]
    dsimp only [antiTuple, shiftXR, Equiv.coe_fn_mk]
    simp only [hjlt, ↓reduceDIte]
    funext v
    split_ifs with hv hjeq
    · exfalso
      apply hpick_notMem v hv
      have : (⟨(pickCoord v hv).1, by have := (pickCoord v hv).2; omega⟩ : Fin (2 * r + 1)) = j :=
        Fin.ext (congrArg Fin.val hjeq).symm
      rwa [this]
    · rfl
    · rfl
  have hshift_bit (c : (Fin r → Bool) → Fin L → ZMod 2) (xR) (v : Fin r → Bool) :
      antiBit (shiftXR c xR).1 v = antiBit xR.1 v := by
    dsimp only [antiBit]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [shiftXR, Equiv.coe_fn_mk]; split_ifs <;> rfl
  have hshift_xor (c : (Fin r → Bool) → Fin L → ZMod 2) (xR) (v : Fin r → Bool) (hv : v ≠ uStar)
      (ℓ : Fin L) :
      antiXor (shiftXR c xR).1 v ℓ = antiXor xR.1 v ℓ + c v ℓ := by
    dsimp only [antiXor]
    set a0 := pickA v hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    have hrest :
        (∑ a ∈ Finset.univ.erase a0, ((shiftXR c xR).1 (antiIdx v a) v).2 ℓ) =
          ∑ a ∈ Finset.univ.erase a0, (xR.1 (antiIdx v a) v).2 ℓ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : antiIdx v a ≠ pickCoord v hv := by
        intro h
        have hval : 2 * a.1 + (if v a then 1 else 0) =
            2 * a0.1 + (if v a0 then 1 else 0) := congrArg Fin.val h
        have haeq : a.1 = a0.1 := by split_ifs at hval <;> omega
        exact Finset.ne_of_mem_erase ha (Fin.ext haeq)
      dsimp only [shiftXR, Equiv.coe_fn_mk]; simp [hv, hne]
    rw [hrest]
    have hpc : antiIdx v a0 = pickCoord v hv := rfl
    dsimp only [shiftXR, Equiv.coe_fn_mk]
    rw [hpc, dite_eq_left hv, ite_eq_left rfl]
    ring
  let mkW (s : (Fin r → Bool) → Fin L → ZMod 2) : AntiAtom r L := fun v => (0, s v)
  by_cases hw_valid : ∀ v, (w v).1 = 0
  · have hw_eq : w = mkW (fun v => (w v).2) := funext fun v => Prod.ext (hw_valid v) rfl
    have heq_prob (s : (Fin r → Bool) → Fin L → ZMod 2) :
        ((antiDist r L).map fun z =>
          (restrictSet (antiSubset uStar) z, z ⟨2 * r, Nat.lt_succ_self _⟩)) (xI, w) =
        ((antiDist r L).map fun z =>
          (restrictSet (antiSubset uStar) z, z ⟨2 * r, Nat.lt_succ_self _⟩)) (xI, mkW s) := by
      let c : (Fin r → Bool) → Fin L → ZMod 2 := fun v ℓ => (w v).2 ℓ - s v ℓ
      dsimp only [antiDist]
      rw [PMF.map_comp]
      conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (shiftXR c), PMF.map_comp]
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun xR => ?_
      have hiff :
          (xI, w) = (restrictSet (antiSubset uStar) (antiTuple (shiftXR c xR)),
            antiTuple (shiftXR c xR) ⟨2 * r, Nat.lt_succ_self _⟩) ↔
          (xI, mkW s) = (restrictSet (antiSubset uStar) (antiTuple xR),
            antiTuple xR ⟨2 * r, Nat.lt_succ_self _⟩) := by
        rw [hshift_I c xR, Prod.mk.injEq, Prod.mk.injEq]
        refine and_congr_right fun hI => ?_
        have hbit_ne : antiBit xR.1 uStar ≠ 1 := by
          have heq : antiBit xR.1 uStar = ∑ a : Fin r,
              (xI ⟨⟨(antiIdx uStar a).1, by have := (antiIdx uStar a).2; omega⟩,
                Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩ uStar).1 := by
            dsimp only [antiBit]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hv := congrFun hI ⟨⟨(antiIdx uStar a).1, by have := (antiIdx uStar a).2; omega⟩,
              Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
            rw [restrictSet_apply] at hv
            dsimp only [antiTuple] at hv
            have hlt := (antiIdx uStar a).2
            simp only [hlt, ↓reduceDIte] at hv
            rw [hv]
          rw [heq]; exact hfalse
        rw [antiTuple_last, antiTuple_last, hw_eq]
        constructor <;> intro h <;> funext v <;> have hv := congrFun h v
        · dsimp only [mkW]
          refine Prod.ext rfl ?_
          have h2 := congrArg Prod.snd hv
          dsimp only [mkW] at h2 ⊢
          rw [hshift_bit c xR v] at h2
          funext ℓ
          have hℓ := congrFun h2 ℓ
          by_cases hvu : v = uStar
          · subst hvu
            simp only [hbit_ne, ↓reduceIte] at hℓ ⊢
            dsimp only [shiftXR, Equiv.coe_fn_mk, c] at hℓ
            have := congrArg (· - (w v).2 ℓ + s v ℓ) hℓ
            calc s v ℓ = (w v).2 ℓ - (w v).2 ℓ + s v ℓ := by ring
              _ = xR.2 v ℓ + ((w v).2 ℓ - s v ℓ) - (w v).2 ℓ + s v ℓ := this
              _ = xR.2 v ℓ := by ring
          · split_ifs at hℓ ⊢
            · rw [hshift_xor c xR v hvu ℓ] at hℓ
              dsimp only [c] at hℓ
              have := congrArg (· - (w v).2 ℓ + s v ℓ) hℓ
              calc s v ℓ = (w v).2 ℓ - (w v).2 ℓ + s v ℓ := by ring
                _ = antiXor xR.1 v ℓ + ((w v).2 ℓ - s v ℓ) - (w v).2 ℓ + s v ℓ := this
                _ = antiXor xR.1 v ℓ := by ring
            · dsimp only [shiftXR, Equiv.coe_fn_mk, c] at hℓ
              have := congrArg (· - (w v).2 ℓ + s v ℓ) hℓ
              calc s v ℓ = (w v).2 ℓ - (w v).2 ℓ + s v ℓ := by ring
                _ = xR.2 v ℓ + ((w v).2 ℓ - s v ℓ) - (w v).2 ℓ + s v ℓ := this
                _ = xR.2 v ℓ := by ring
        · dsimp only [mkW]
          refine Prod.ext rfl ?_
          have h2 := congrArg Prod.snd hv
          dsimp only [mkW] at h2 ⊢
          rw [hshift_bit c xR v]
          funext ℓ
          have hℓ := congrFun h2 ℓ
          by_cases hvu : v = uStar
          · subst hvu
            simp only [hbit_ne, ↓reduceIte] at hℓ ⊢
            dsimp only [shiftXR, Equiv.coe_fn_mk, c]
            rw [← hℓ]; ring
          · split_ifs at hℓ ⊢
            · rw [hshift_xor c xR v hvu ℓ]; dsimp only [c]; rw [← hℓ]; ring
            · dsimp only [shiftXR, Equiv.coe_fn_mk, c]; rw [← hℓ]; ring
      simp [hiff]
    set J := (antiDist r L).map fun z =>
      (restrictSet (antiSubset uStar) z, z ⟨2 * r, Nat.lt_succ_self _⟩)
    have hsum_le : (∑ s : (Fin r → Bool) → Fin L → ZMod 2, (J (xI, mkW s)).toReal) ≤
        ((antiDist r L).map (restrictSet (antiSubset uStar)) xI).toReal := by
      have hmarg : (antiDist r L).map (restrictSet (antiSubset uStar)) = J.map Prod.fst := by
        dsimp only [J]; rw [PMF.map_comp]; rfl
      rw [hmarg, map_apply_toReal, Fintype.sum_prod_type]
      have hcollapse : (∑ a : antiSubset uStar → AntiAtom r L, ∑ b : AntiAtom r L,
          if xI = a then (J (a, b)).toReal else 0) = ∑ b : AntiAtom r L, (J (xI, b)).toReal := by
        rw [Finset.sum_comm]; simp
      rw [hcollapse]
      have hinj : Function.Injective mkW := fun s₁ s₂ h =>
        funext fun v => congrArg Prod.snd (congrFun h v)
      calc ∑ s : (Fin r → Bool) → Fin L → ZMod 2, (J (xI, mkW s)).toReal
          = ∑ b ∈ Finset.univ.image mkW, (J (xI, b)).toReal := by
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        _ ≤ ∑ b : AntiAtom r L, (J (xI, b)).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    have hconst_sum : (∑ s : (Fin r → Bool) → Fin L → ZMod 2, (J (xI, mkW s)).toReal) =
        (2 : ℝ) ^ (2 ^ r * L) * (J (xI, w)).toReal := by
      have hcard : (Fintype.card ((Fin r → Bool) → Fin L → ZMod 2) : ℝ) =
          (2 : ℝ) ^ (2 ^ r * L) := by
        simp [Fintype.card_pi, Fintype.card_bool, ZMod.card, ← pow_mul, mul_comm]
      calc ∑ s : (Fin r → Bool) → Fin L → ZMod 2, (J (xI, mkW s)).toReal
          = ∑ _s : (Fin r → Bool) → Fin L → ZMod 2, (J (xI, w)).toReal :=
            Finset.sum_congr rfl fun s _ => congrArg ENNReal.toReal (heq_prob s).symm
        _ = (2 : ℝ) ^ (2 ^ r * L) * (J (xI, w)).toReal := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [hconst_sum] at hsum_le
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ r * L) := by positivity
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ hpos, mul_comm]
    exact hsum_le
  · push Not at hw_valid
    obtain ⟨v₀, hv₀⟩ := hw_valid
    have hzero : ((antiDist r L).map fun z =>
        (restrictSet (antiSubset uStar) z, z ⟨2 * r, Nat.lt_succ_self _⟩)) (xI, w) = 0 := by
      dsimp only [antiDist]
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun xR _ => ?_
      split_ifs with h
      · exfalso
        have h2 := congrFun (Prod.mk.inj h).2 v₀
        rw [antiTuple_last] at h2
        exact hv₀ (congrArg Prod.fst h2)
      · rfl
    rw [hzero, ENNReal.toReal_zero]
    positivity

/-- Binary entropy upper bound: if `H(p) ≥ 9 / 10` for `p : PMF (ZMod 2)`, then
`1 / 4 ≤ (p 1).toReal ∧ (p 1).toReal ≤ 3 / 4`. -/
private theorem zmod2_entropy_ge_imp_balanced (p : PMF (ZMod 2)) (hH : (9 / 10 : ℝ) ≤ entropy p) :
    (1 / 4 : ℝ) ≤ (p 1).toReal ∧ (p 1).toReal ≤ 3 / 4 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsum_zmod : ∀ f : ZMod 2 → ℝ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f => by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hsum : (p 0).toReal + (p 1).toReal = 1 := by
    have := sum_toReal p; rwa [hsum_zmod] at this
  have h0_nn : 0 ≤ (p 0).toReal := ENNReal.toReal_nonneg
  have h1_nn : 0 ≤ (p 1).toReal := ENNReal.toReal_nonneg
  have hkl_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
      entropy p * Real.log 2 ≤ -((p 1).toReal * Real.log q + (p 0).toReal * Real.log (1 - q)) := by
    have hstep (x r : ℝ) (hx : 0 ≤ x) (hr : 0 < r) : x - r ≤ x * Real.log (x / r) := by
      rcases hx.eq_or_lt with rfl | hx_pos
      · simp; linarith
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hr hx_pos)
        rw [Real.log_div hr.ne' hx_pos.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx_pos.ne', mul_one] at h2
        rw [Real.log_div hx_pos.ne' hr.ne']
        linarith
    have h1 := hstep (p 1).toReal q h1_nn hq0
    have h2 := hstep (p 0).toReal (1 - q) h0_nn (by linarith)
    have hent : entropy p * Real.log 2 =
        Real.negMulLog (p 0).toReal + Real.negMulLog (p 1).toReal := by
      rw [entropy_eq_sum, hsum_zmod, div_mul_cancel₀ _ hlog2_pos.ne']
    rw [hent]
    have ht1 : Real.negMulLog (p 1).toReal + (p 1).toReal * Real.log q =
        -((p 1).toReal * Real.log ((p 1).toReal / q)) := by
      rcases h1_nn.eq_or_lt with h0 | hpos
      · simp [← h0, Real.negMulLog]
      · rw [Real.log_div hpos.ne' hq0.ne', Real.negMulLog]; ring
    have ht2 : Real.negMulLog (p 0).toReal + (p 0).toReal * Real.log (1 - q) =
        -((p 0).toReal * Real.log ((p 0).toReal / (1 - q))) := by
      rcases h0_nn.eq_or_lt with h0 | hpos
      · simp [← h0, Real.negMulLog]
      · rw [Real.log_div hpos.ne' (by linarith), Real.negMulLog]; ring
    linarith
  have hlog34 : -Real.log (3 / 4 : ℝ) ≤ 1 / 3 := by
    rw [← Real.log_inv, show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hlog14 : -Real.log (1 / 4 : ℝ) = 2 * Real.log 2 := by
    rw [← Real.log_inv, show (1 / 4 : ℝ)⁻¹ = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hlog_cmp : -Real.log (3 / 4 : ℝ) ≤ -Real.log (1 / 4 : ℝ) := by
    rw [neg_le_neg_iff]
    exact Real.log_le_log (by norm_num) (by norm_num)
  constructor
  · by_contra hlt
    push Not at hlt
    have hb := hkl_bound (1 / 4) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hb
    have hlin : -((p 1).toReal * Real.log (1 / 4) + (p 0).toReal * Real.log (3 / 4)) =
        (p 1).toReal * (-Real.log (1 / 4) - (-Real.log (3 / 4))) + (-Real.log (3 / 4)) := by
      have : (p 0).toReal = 1 - (p 1).toReal := by linarith
      rw [this]; ring
    rw [hlin] at hb
    have hstep := mul_le_mul_of_nonneg_right hlt.le
      (by linarith : 0 ≤ -Real.log (1 / 4) - (-Real.log (3 / 4)))
    nlinarith
  · by_contra hgt
    push Not at hgt
    have hb := hkl_bound (3 / 4) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hb
    have hq_lt : (p 0).toReal < 1 / 4 := by linarith
    have hlin : -((p 1).toReal * Real.log (3 / 4) + (p 0).toReal * Real.log (1 / 4)) =
        (p 0).toReal * (-Real.log (1 / 4) - (-Real.log (3 / 4))) + (-Real.log (3 / 4)) := by
      have : (p 1).toReal = 1 - (p 0).toReal := by linarith
      rw [this]; ring
    rw [hlin] at hb
    have hstep := mul_le_mul_of_nonneg_right hq_lt.le
      (by linarith : 0 ≤ -Real.log (1 / 4) - (-Real.log (3 / 4)))
    nlinarith

private theorem entropy_le_sum_fin_local {α : Type*} [Finite α] :
    ∀ {k : ℕ} (q : PMF (Fin k → α)), entropy q ≤ ∑ j : Fin k, entropy (q.map (· j))
  | 0, q => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact le_of_eq (entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton)
  | k + 1, q => by
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) := (Fin.consEquiv (fun _ => α)).symm
    have he : entropy q = entropy (q.map e) := (entropy_map_of_injective q e.injective).symm
    have h2 := entropy_le_entropy_map_fst_add_entropy_map_snd (q.map e)
    have hf1 : (q.map e).map Prod.fst = q.map (· 0) := by rw [PMF.map_comp]; rfl
    have hf2 : (q.map e).map Prod.snd = q.map (fun s (j : Fin k) => s j.succ) := by
      rw [PMF.map_comp]; rfl
    rw [hf1, hf2] at h2
    have ihq := entropy_le_sum_fin_local (q.map (fun s (j : Fin k) => s j.succ))
    have hcomp (j : Fin k) :
        (q.map (fun s (j : Fin k) => s j.succ)).map (· j) = q.map (· j.succ) := by
      rw [PMF.map_comp]; rfl
    simp_rw [hcomp] at ihq
    rw [Fin.sum_univ_succ]
    linarith

/-- **Disproof of the literal arbitrary-subset version of `thm:strong_chain_rule_min`
(`main.tex:1197-1203`)**: for ANY universal constants `C_bits, C_err > 0`, there exist a finite
alphabet `α = AntiAtom r L`, length `t = 2r + 1`, distribution `μ = antiDist r L`, `ε = 1/4`, and
`δ > 0` such that NO disjoint collection `ℬ` with bit budget `log₂ |ℬ| ≤ C_bits · t · (...)` and
coverage `∑_{B ∈ ℬ} μ(B) ≥ 1 - ε` satisfies `|H̃_∞(X_i | X_I, B) - H_∞(X_i | X_I, B)| ≤ C_err · δ`
for every `B ∈ ℬ`, `i : Fin t`, and `I ⊆ {j | j < i}`. -/
theorem thm_strong_chain_rule_min_arbitrary_subset_counterexample
    (C_bits C_err : ℝ) (hCb : 0 < C_bits) (hCe : 0 < C_err) :
    ∃ (r L : ℕ) (_ : 0 < r) (δ : ℝ) (_ : 0 < δ),
      let α := AntiAtom r L
      let t := 2 * r + 1
      let ε : ℝ := 1 / 4
      let μ := antiDist r L
      ¬ ∃ (cB : Finset (Finset (Fin t → α))),
        (cB : Set (Finset (Fin t → α))).PairwiseDisjoint id ∧
        Real.logb 2 (cB.card : ℝ) ≤
          C_bits * (t : ℝ) *
            (Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) +
              Real.logb 2 (Real.logb 2 ε⁻¹ + 2) +
              Real.logb 2 ((t : ℝ) / δ + 2)) ∧
        1 - ε ≤ ∑ B ∈ cB, (μ.toOuterMeasure (B : Set (Fin t → α))).toReal ∧
        ∀ B ∈ cB, ∀ (hB : ∃ x ∈ (B : Set (Fin t → α)), x ∈ μ.support),
          ∀ (i : Fin t) (I : Finset (Fin t)), (∀ j ∈ I, j.1 < i.1) →
            let ν := μ.filter (B : Set (Fin t → α)) hB
            let JI := ν.map fun x => (restrictSet I x, x i)
            |avgMinEntropy JI - worstMinEntropy JI| ≤ C_err * δ := by
  classical
  set δ : ℝ := 1 / (10 * (C_err + 1))
  have hδ_pos : 0 < δ := by positivity
  have hCδ : C_err * δ < 1 / 10 := by
    dsimp only [δ]
    rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set K0 : ℝ := C_bits * 3 * (6 + Real.logb 2 (30 * (C_err + 1) + 2) + 4) + 20
  have hK0_ge20 : 20 ≤ K0 := by
    have : 0 ≤ Real.logb 2 (30 * (C_err + 1) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    dsimp only [K0]; nlinarith
  have hK0_pos : 0 < K0 := by linarith
  have hpow3 : ∀ m : ℕ, 10 ≤ m → m ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk3 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        have h1 : 10 * k ^ 2 ≤ k ^ 3 := by
          calc 10 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
            _ = k ^ 3 := by ring
        have h2 : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
        nlinarith
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hk3
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  let r : ℕ := max 20 (Nat.ceil (640 * K0) + 10)
  have hr_ge20 : 20 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := by omega
  have hr_ge_K : 640 * K0 ≤ (r : ℝ) := by
    have h1 : Nat.ceil (640 * K0) ≤ r := le_trans (Nat.le_add_right _ 10) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hpow_big : 640 * K0 * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := by
    have h1 : (r : ℝ) ^ 3 ≤ (2 : ℝ) ^ r := by exact_mod_cast hpow3 r (by omega)
    nlinarith
  let L : ℕ := 2 ^ (r - 4)
  refine ⟨r, L, hr_pos, δ, hδ_pos, ?_⟩
  intro α t ε μ
  rintro ⟨cB, -, hcard_bd, hcov, hmatch⟩
  set M_bd : ℝ := C_bits * (t : ℝ) *
    (Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) +
      Real.logb 2 (Real.logb 2 ε⁻¹ + 2) +
      Real.logb 2 ((t : ℝ) / δ + 2))
  have hM_le : M_bd ≤ K0 * (r : ℝ) ^ 2 := by
    have hr_real : (20 : ℝ) ≤ r := by exact_mod_cast hr_ge20
    have hcard_α : (Fintype.card α : ℝ) = (2 : ℝ) ^ ((L + 1) * 2 ^ r) := by
      dsimp only [α, AntiAtom]
      simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, ZMod.card,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      rw [← pow_succ', ← pow_mul]
    have hlogα : Real.logb 2 (Fintype.card α : ℝ) = ((L + 1) * 2 ^ r : ℕ) := by
      rw [hcard_α, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hloglogα : Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) ≤ 2 * (r : ℝ) := by
      rw [hlogα]
      have hle : (((L + 1) * 2 ^ r : ℕ) : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * r) := by
        have hLle : L + 1 ≤ 2 ^ r - 1 := by
          dsimp only [L]
          have h1 : 2 ^ (r - 4) * 16 = 2 ^ r := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
          have h2 : 1 ≤ 2 ^ (r - 4) := Nat.one_le_pow _ _ (by norm_num)
          omega
        have hnat : (L + 1) * 2 ^ r + 2 ≤ 2 ^ (2 * r) := by
          have h1 : (L + 1) * 2 ^ r ≤ (2 ^ r - 1) * 2 ^ r := Nat.mul_le_mul_right _ hLle
          have h2 : 2 ≤ 2 ^ r := by
            have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
            simpa using this
          have h3 : (2 ^ r - 1) * 2 ^ r + 2 ^ r = 2 ^ (2 * r) := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel, ← pow_add, two_mul]
            exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
          omega
        exact_mod_cast hnat
      calc Real.logb 2 ((((L + 1) * 2 ^ r : ℕ) : ℝ) + 2)
          ≤ Real.logb 2 ((2 : ℝ) ^ (2 * r)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = 2 * (r : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
            push_cast; ring
    have hloglogε : Real.logb 2 (Real.logb 2 ε⁻¹ + 2) = 2 := by
      dsimp only [ε]
      rw [show ((1 / 4 : ℝ)⁻¹) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one,
        show ((2 : ℕ) : ℝ) + 2 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
      norm_cast
    have hlogtδ : Real.logb 2 ((t : ℝ) / δ + 2) ≤
        (r : ℝ) + Real.logb 2 (30 * (C_err + 1) + 2) := by
      have ht_le : (t : ℝ) ≤ 3 * (r : ℝ) := by dsimp only [t]; push_cast; linarith
      have harg_le : (t : ℝ) / δ + 2 ≤ (2 : ℝ) ^ r * (30 * (C_err + 1) + 2) := by
        have h1 : (t : ℝ) / δ = (t : ℝ) * (10 * (C_err + 1)) := by dsimp only [δ]; field_simp
        have h2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        rw [h1]; nlinarith
      calc Real.logb 2 ((t : ℝ) / δ + 2)
          ≤ Real.logb 2 ((2 : ℝ) ^ r * (30 * (C_err + 1) + 2)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_le
        _ = (r : ℝ) + Real.logb 2 (30 * (C_err + 1) + 2) := by
            rw [Real.logb_mul (by positivity) (by linarith), Real.logb_pow,
              Real.logb_self_eq_one (by norm_num), mul_one]
    have ht_le3r : (t : ℝ) ≤ 3 * (r : ℝ) := by dsimp only [t]; push_cast; linarith
    have hsum_logs : Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) +
        Real.logb 2 (Real.logb 2 ε⁻¹ + 2) + Real.logb 2 ((t : ℝ) / δ + 2) ≤
        (6 + Real.logb 2 (30 * (C_err + 1) + 2) + 4) * (r : ℝ) := by
      have hnn : 0 ≤ Real.logb 2 (30 * (C_err + 1) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      nlinarith
    have hnn_sum : 0 ≤ Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) +
        Real.logb 2 (Real.logb 2 ε⁻¹ + 2) + Real.logb 2 ((t : ℝ) / δ + 2) := by
      have h1 : 0 ≤ Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by
          have : 0 ≤ Real.logb 2 (Fintype.card α : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
          linarith)
      have h3 : 0 ≤ Real.logb 2 ((t : ℝ) / δ + 2) :=
        Real.logb_nonneg (by norm_num) (by
          have hnn : (0 : ℝ) ≤ (t : ℝ) / δ := by positivity
          linarith)
      linarith
    calc M_bd ≤ C_bits * (3 * (r : ℝ)) *
            ((6 + Real.logb 2 (30 * (C_err + 1) + 2) + 4) * (r : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_le3r hCb.le) hsum_logs hnn_sum (by positivity)
      _ = (C_bits * 3 * (6 + Real.logb 2 (30 * (C_err + 1) + 2) + 4)) * (r : ℝ) ^ 2 := by ring
      _ ≤ K0 * (r : ℝ) ^ 2 := by dsimp only [K0]; nlinarith [sq_nonneg (r : ℝ)]
  have hcB_ne : cB.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hcov
    dsimp only [ε] at hcov; linarith
  have hcB_pos : (0 : ℝ) < cB.card := Nat.cast_pos.mpr hcB_ne.card_pos
  have hcard_rpow : (cB.card : ℝ) ≤ (2 : ℝ) ^ M_bd :=
    (Real.logb_le_iff_le_rpow (by norm_num) hcB_pos).mp hcard_bd
  have hex_heavy : ∃ B ∈ cB, (2 : ℝ) ^ (-(M_bd + 1)) ≤
      (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := by
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ B ∈ cB, (μ.toOuterMeasure (B : Set (Fin t → α))).toReal) <
        (cB.card : ℝ) * (2 : ℝ) ^ (-(M_bd + 1)) := by
      calc ∑ B ∈ cB, (μ.toOuterMeasure (B : Set (Fin t → α))).toReal
          < ∑ _B ∈ cB, (2 : ℝ) ^ (-(M_bd + 1)) := Finset.sum_lt_sum_of_nonempty hcB_ne hall
        _ = (cB.card : ℝ) * (2 : ℝ) ^ (-(M_bd + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle_half : (cB.card : ℝ) * (2 : ℝ) ^ (-(M_bd + 1)) ≤ 1 / 2 := by
      calc (cB.card : ℝ) * (2 : ℝ) ^ (-(M_bd + 1))
          ≤ (2 : ℝ) ^ M_bd * (2 : ℝ) ^ (-(M_bd + 1)) :=
            mul_le_mul_of_nonneg_right hcard_rpow (by positivity)
        _ = (2 : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ = 1 / 2 := by norm_num
    dsimp only [ε] at hcov; linarith
  obtain ⟨B, hBmem, hBheavy⟩ := hex_heavy
  have hBpos : 0 < (μ.toOuterMeasure (B : Set (Fin t → α))).toReal :=
    lt_of_lt_of_le (by positivity) hBheavy
  have hBsupp : ∃ x ∈ (B : Set (Fin t → α)), x ∈ μ.support :=
    (toOuterMeasure_toReal_pos_iff μ (B : Set (Fin t → α))).mp hBpos
  set ν := μ.filter (B : Set (Fin t → α)) hBsupp
  let getE : (Fin t → α) → ((Fin r → Bool) → ZMod 2) :=
    fun z u => antiBit (fun j : Fin (2 * r) => z ⟨j.1, by omega⟩) u
  have hμE : μ.map getE = PMF.uniformOfFintype ((Fin r → Bool) → ZMod 2) := by
    have hcomp : getE ∘ antiTuple = fun xR => fun u => antiBit xR.1 u := by
      funext xR u; dsimp only [Function.comp, getE, antiTuple]
      congr 1; funext j; simp [j.2]
    dsimp only [μ, antiDist]
    rw [PMF.map_comp, hcomp]
    have hprod : (PMF.uniformOfFintype
        ((Fin (2 * r) → AntiAtom r L) × ((Fin r → Bool) → Fin L → ZMod 2))).map
          (fun xR => fun u => antiBit xR.1 u) =
        ((PMF.uniformOfFintype
            ((Fin (2 * r) → AntiAtom r L) × ((Fin r → Bool) → Fin L → ZMod 2))).map Prod.fst).map
          (fun x u => antiBit x u) := by
      rw [PMF.map_comp]; rfl
    rw [hprod, PMF.uniformOfFintype_prod_map_fst]
    exact antiBit_uniform hr_pos
  have hH_E : ((2 ^ r : ℕ) : ℝ) - (M_bd + 1) ≤ entropy (ν.map getE) := by
    have hmin_E : ((2 ^ r : ℕ) : ℝ) - (M_bd + 1) ≤ minEntropy (ν.map getE) := by
      rw [le_minEntropy_iff]
      intro e
      have hle_filter : ((ν.map getE) e).toReal ≤
          ((μ.map getE) e).toReal / (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := by
        rw [map_apply_toReal, map_apply_toReal, Finset.sum_div]
        refine Finset.sum_le_sum fun z _ => ?_
        split_ifs
        · rw [filter_apply_toReal]
          split_ifs <;> [exact le_rfl; exact div_nonneg ENNReal.toReal_nonneg hBpos.le]
        · simp
      have hμe : ((μ.map getE) e).toReal = (2 : ℝ) ^ (-((2 ^ r : ℕ) : ℝ)) := by
        rw [hμE, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
        have hcard :
            (Fintype.card ((Fin r → Bool) → ZMod 2) : ℝ≥0∞).toReal = (2 : ℝ) ^ (2 ^ r) := by
          simp [Fintype.card_pi, Fintype.card_bool, ZMod.card]
        rw [hcard, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      calc ((ν.map getE) e).toReal
          ≤ (2 : ℝ) ^ (-((2 ^ r : ℕ) : ℝ)) /
              (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := hμe ▸ hle_filter
        _ ≤ (2 : ℝ) ^ (-((2 ^ r : ℕ) : ℝ)) / (2 : ℝ) ^ (-(M_bd + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hBheavy
        _ = (2 : ℝ) ^ (-(((2 ^ r : ℕ) : ℝ) - (M_bd + 1))) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    exact hmin_E.trans ((fact_renyi _).1.trans (fact_renyi _).2)
  have hsubadd : entropy (ν.map getE) ≤
      ∑ u : Fin r → Bool, entropy ((ν.map getE).map fun e => e u) := by
    let eqIdx : (Fin r → Bool) ≃ Fin (2 ^ r) :=
      (Fintype.equivFin (Fin r → Bool)).trans
        (finCongr (by simp [Fintype.card_pi, Fintype.card_bool]))
    let equiv : ((Fin r → Bool) → ZMod 2) ≃ (Fin (2 ^ r) → ZMod 2) :=
      Equiv.arrowCongr eqIdx (Equiv.refl (ZMod 2))
    have h1 := entropy_le_sum_fin_local ((ν.map getE).map equiv)
    rw [entropy_map_of_injective _ equiv.injective] at h1
    refine h1.trans_eq ?_
    rw [← Equiv.sum_comp eqIdx]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [PMF.map_comp]
    congr 1; funext e
    dsimp only [Function.comp, equiv, Equiv.arrowCongr]
    simp
  have hex_u : ∃ uStar : Fin r → Bool,
      (9 / 10 : ℝ) ≤ entropy ((ν.map getE).map fun e => e uStar) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ u : Fin r → Bool, entropy ((ν.map getE).map fun e => e u) <
        ((2 ^ r : ℕ) : ℝ) * (9 / 10 : ℝ) := by
      have hcard : (Fintype.card (Fin r → Bool) : ℝ) = ((2 ^ r : ℕ) : ℝ) := by
        simp [Fintype.card_pi, Fintype.card_bool]
      calc ∑ u : Fin r → Bool, entropy ((ν.map getE).map fun e => e u)
          < ∑ _u : Fin r → Bool, (9 / 10 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hall u
        _ = ((2 ^ r : ℕ) : ℝ) * (9 / 10 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hsmall : M_bd + 1 ≤ ((2 ^ r : ℕ) : ℝ) / 10 := by
      have h1 : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge20
      have hr2 : (400 : ℝ) ≤ (r : ℝ) ^ 2 := by
        have := mul_le_mul h1 h1 (by norm_num) (by linarith)
        linarith
      have h1_le : (1 : ℝ) ≤ K0 * (r : ℝ) ^ 2 := by
        have := mul_le_mul hK0_ge20 hr2 (by norm_num) hK0_pos.le
        linarith
      have h2 : M_bd + 1 ≤ 2 * K0 * (r : ℝ) ^ 2 := by linarith
      have h3 : 20 * K0 * (r : ℝ) ^ 2 ≤ ((2 ^ r : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have hnn : 0 ≤ K0 * (r : ℝ) ^ 2 := mul_nonneg hK0_pos.le (sq_nonneg _)
        linarith
      linarith
    linarith
  obtain ⟨uStar, huStar_H⟩ := hex_u
  have huStar_bal := zmod2_entropy_ge_imp_balanced _ huStar_H
  set iLast : Fin t := ⟨2 * r, Nat.lt_succ_self _⟩
  set I := antiSubset uStar
  set JI := ν.map fun z => (restrictSet I z, z iLast)
  have hmatch_u := hmatch B hBmem hBsupp iLast I (antiSubset_lt_last uStar)
  let evalE : (I → α) → ZMod 2 := fun xI =>
    ∑ a : Fin r,
      (xI ⟨⟨(antiIdx uStar a).1, by have := (antiIdx uStar a).2; omega⟩,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩ uStar).1
  have hevalE_eq (z : Fin t → α) : evalE (restrictSet I z) = getE z uStar := rfl
  have hprob_one :
      (∑ xI : I → α, if evalE xI = 1 then ((JI.map Prod.fst) xI).toReal else 0) =
        (((ν.map getE).map fun e => e uStar) 1).toReal := by
    have hmap : ((ν.map getE).map fun e => e uStar) = (JI.map Prod.fst).map evalE := by
      dsimp only [JI]
      simp only [PMF.map_comp]
      rfl
    rw [hmap, map_apply_toReal]
    refine Finset.sum_congr rfl fun xI _ => ?_
    by_cases h : evalE xI = 1
    · simp [h]
    · simp [h, Ne.symm h]
  set gMax : ℝ := (2 : ℝ) ^ (-worstMinEntropy JI)
  have hgMax_ge_cond : ∀ xI ∈ (JI.map Prod.fst).support,
      (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI)) ≤ gMax := by
    intro xI hxI
    have hbdd : BddBelow (Set.range fun b : (JI.map Prod.fst).support =>
        minEntropy (conditionalSnd JI b)) :=
      ⟨0, by rintro _ ⟨b, rfl⟩; exact minEntropy_nonneg _⟩
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (ciInf_le hbdd ⟨xI, hxI⟩))
  have hex_xI0 : ∃ xI₀ ∈ (JI.map Prod.fst).support, evalE xI₀ = 1 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ xI : I → α, if evalE xI = 1 then ((JI.map Prod.fst) xI).toReal else 0) = 0 := by
      refine Finset.sum_eq_zero fun xI _ => ?_
      split_ifs with he
      · have hns : xI ∉ (JI.map Prod.fst).support := fun hm => hall xI hm he
        rw [((JI.map Prod.fst).apply_eq_zero_iff xI).mpr hns, ENNReal.toReal_zero]
      · rfl
    rw [h0] at hprob_one; linarith [huStar_bal.1]
  obtain ⟨xI₀, hxI₀_supp, hxI₀_one⟩ := hex_xI0
  have hsupp_card : ((conditionalSnd JI xI₀).support.ncard : ℝ) ≤ (2 : ℝ) ^ ((2 ^ r - 1) * L) := by
    let targetZ : Fin L → ZMod 2 := fun ℓ =>
      ∑ a : Fin r,
        (xI₀ ⟨⟨(antiIdx uStar a).1, by have := (antiIdx uStar a).2; omega⟩,
          Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩ uStar).2 ℓ
    let embed : ({v : Fin r → Bool // v ≠ uStar} → Fin L → ZMod 2) → AntiAtom r L := fun f v =>
      if hv : v = uStar then (0, targetZ) else (0, f ⟨v, hv⟩)
    have hsub :
        (conditionalSnd JI xI₀).support ⊆ (Finset.univ.image embed : Set (AntiAtom r L)) := by
      intro w hw
      have hJw : (xI₀, w) ∈ JI.support := by
        rw [PMF.mem_support_iff, ← marginal_mul_conditionalSnd JI xI₀ w]
        exact mul_ne_zero hxI₀_supp hw
      rw [PMF.support_map] at hJw
      obtain ⟨z, hzν, hzeq⟩ := hJw
      have hzμ : z ∈ μ.support := ((PMF.mem_support_filter_iff hBsupp).mp hzν).2
      dsimp only [μ, antiDist] at hzμ
      rw [PMF.support_map] at hzμ
      obtain ⟨xR, -, rfl⟩ := hzμ
      have hxI_eq : restrictSet I (antiTuple xR) = xI₀ := (Prod.mk.inj hzeq).1
      have hw_eq : antiTuple xR iLast = w := (Prod.mk.inj hzeq).2
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun v => (w v.1).2, Finset.mem_univ _, ?_⟩
      funext v
      dsimp only [embed]
      rw [← hw_eq, antiTuple_last]
      split_ifs with hv
      · rw [hv]
        have hbit1 : antiBit xR.1 uStar = 1 := by
          rw [← hxI₀_one, ← hxI_eq, hevalE_eq]
          dsimp only [getE, antiTuple, antiBit]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp
        have hxor1 : antiXor xR.1 uStar = targetZ := by
          funext ℓ
          dsimp only [antiXor, targetZ]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hval := congrFun hxI_eq
            ⟨⟨(antiIdx uStar a).1, by have := (antiIdx uStar a).2; omega⟩,
              Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
          rw [restrictSet_apply] at hval
          dsimp only [antiTuple] at hval
          have hlt := (antiIdx uStar a).2
          simp only [hlt, ↓reduceDIte] at hval
          rw [hval]
        simp [hbit1, hxor1]
      · simp
    have hnc : (conditionalSnd JI xI₀).support.ncard ≤ (Finset.univ.image embed).card := by
      have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rwa [Set.ncard_coe_finset] at h
    have himg : (Finset.univ.image embed).card ≤ 2 ^ ((2 ^ r - 1) * L) := by
      calc (Finset.univ.image embed).card
          ≤ Fintype.card ({v : Fin r → Bool // v ≠ uStar} → Fin L → ZMod 2) := Finset.card_image_le
        _ = 2 ^ ((2 ^ r - 1) * L) := by
            simp only [Fintype.card_pi, Fintype.card_bool, ZMod.card, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_subtype_compl,
              Fintype.card_subtype_eq]
            rw [← pow_mul, mul_comm]
    exact_mod_cast hnc.trans himg
  have hgMax_lb : (2 : ℝ) ^ (-(((2 ^ r - 1) * L : ℕ) : ℝ)) ≤ gMax := by
    have hle_exp : minEntropy (conditionalSnd JI xI₀) ≤ ((2 ^ r - 1) * L : ℕ) := by
      have h2 := (cl_min_entropy_supp (conditionalSnd JI xI₀)).trans hsupp_card
      rw [← Real.rpow_natCast] at h2
      exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2
    calc (2 : ℝ) ^ (-(((2 ^ r - 1) * L : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI₀)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hle_exp)
      _ ≤ gMax := hgMax_ge_cond xI₀ hxI₀_supp
  have havg_ub : avgGuessProb JI ≤
      (3 / 4 : ℝ) * gMax + (2 : ℝ) ^ (M_bd + 1 - ((2 ^ r * L : ℕ) : ℝ)) := by
    have hsplit : avgGuessProb JI =
        (∑ xI : I → α, if evalE xI = 1 then
            ((JI.map Prod.fst) xI).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI)) else 0) +
        (∑ xI : I → α, if evalE xI ≠ 1 then
            ((JI.map Prod.fst) xI).toReal *
              (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI)) else 0) := by
      rw [avgGuessProb_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xI _ => by by_cases h : evalE xI = 1 <;> simp [h]
    rw [hsplit]
    have hpart1 :
        (∑ xI : I → α, if evalE xI = 1 then
            ((JI.map Prod.fst) xI).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI)) else 0) ≤
        (3 / 4 : ℝ) * gMax := by
      calc ∑ xI : I → α, (if evalE xI = 1 then
              ((JI.map Prod.fst) xI).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI)) else 0)
          ≤ ∑ xI : I → α, (if evalE xI = 1 then ((JI.map Prod.fst) xI).toReal * gMax else 0) := by
            refine Finset.sum_le_sum fun xI _ => ?_
            split_ifs
            · by_cases hxI : xI ∈ (JI.map Prod.fst).support
              · exact mul_le_mul_of_nonneg_left (hgMax_ge_cond xI hxI) ENNReal.toReal_nonneg
              · rw [((JI.map Prod.fst).apply_eq_zero_iff xI).mpr hxI, ENNReal.toReal_zero,
                  zero_mul, zero_mul]
            · exact le_rfl
        _ = (∑ xI : I → α, if evalE xI = 1 then ((JI.map Prod.fst) xI).toReal else 0) * gMax := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun xI _ => by split_ifs <;> ring
        _ ≤ (3 / 4 : ℝ) * gMax := by
            rw [hprob_one]
            exact mul_le_mul_of_nonneg_right huStar_bal.2 (by positivity)
    have hpart2 :
        (∑ xI : I → α, if evalE xI ≠ 1 then
            ((JI.map Prod.fst) xI).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI)) else 0) ≤
        (2 : ℝ) ^ (M_bd + 1 - ((2 ^ r * L : ℕ) : ℝ)) := by
      calc ∑ xI : I → α, (if evalE xI ≠ 1 then
              ((JI.map Prod.fst) xI).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd JI xI)) else 0)
          ≤ ∑ xI : I → α, (((μ.map (restrictSet I)) xI).toReal *
              (2 : ℝ) ^ (-((2 ^ r * L : ℕ) : ℝ))) /
              (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := by
            refine Finset.sum_le_sum fun xI _ => ?_
            split_ifs with hf
            · obtain ⟨w, -, hw⟩ := two_rpow_neg_minEntropy_eq_sup (conditionalSnd JI xI)
              rw [← hw, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
              have hle_filt : (JI (xI, w)).toReal ≤
                  ((μ.map fun z => (restrictSet I z, z iLast)) (xI, w)).toReal /
                    (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := by
                dsimp only [JI]
                rw [map_apply_toReal, map_apply_toReal, Finset.sum_div]
                refine Finset.sum_le_sum fun z _ => ?_
                split_ifs
                · rw [filter_apply_toReal]
                  split_ifs <;> [exact le_rfl; exact div_nonneg ENNReal.toReal_nonneg hBpos.le]
                · simp
              exact hle_filt.trans (div_le_div_of_nonneg_right
                (antiDist_pair_le_of_false uStar xI w hf) hBpos.le)
            · positivity
        _ = ((∑ xI : I → α, ((μ.map (restrictSet I)) xI).toReal) *
              (2 : ℝ) ^ (-((2 ^ r * L : ℕ) : ℝ))) /
              (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := by
            rw [← Finset.sum_div, ← Finset.sum_mul]
        _ = (2 : ℝ) ^ (-((2 ^ r * L : ℕ) : ℝ)) /
              (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := by rw [sum_toReal, one_mul]
        _ ≤ (2 : ℝ) ^ (-((2 ^ r * L : ℕ) : ℝ)) / (2 : ℝ) ^ (-(M_bd + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hBheavy
        _ = (2 : ℝ) ^ (M_bd + 1 - ((2 ^ r * L : ℕ) : ℝ)) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    exact add_le_add hpart1 hpart2
  have hL_big : M_bd + 5 ≤ (L : ℝ) := by
    have h1 : (16 : ℝ) * (L : ℝ) = (2 : ℝ) ^ r := by
      have hnat : 16 * L = 2 ^ r := by
        dsimp only [L]
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
      exact_mod_cast hnat
    have h2 : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge20
    have hr2 : (400 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have := mul_le_mul h2 h2 (by norm_num) (by linarith)
      linarith
    have h5 : (5 : ℝ) ≤ K0 * (r : ℝ) ^ 2 := by
      have := mul_le_mul hK0_ge20 hr2 (by norm_num) hK0_pos.le
      linarith
    have hnn : 0 ≤ K0 * (r : ℝ) ^ 2 := mul_nonneg hK0_pos.le (sq_nonneg _)
    linarith
  have htail_le : (2 : ℝ) ^ (M_bd + 1 - ((2 ^ r * L : ℕ) : ℝ)) ≤ (1 / 16 : ℝ) * gMax := by
    have hexp_eq : M_bd + 1 - ((2 ^ r * L : ℕ) : ℝ) =
        (M_bd + 1 - (L : ℝ)) + (-(((2 ^ r - 1) * L : ℕ) : ℝ)) := by
      have h1 : (2 ^ r - 1) * L + L = 2 ^ r * L := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero (by positivity))
      have h1r : ((2 ^ r * L : ℕ) : ℝ) = (((2 ^ r - 1) * L : ℕ) : ℝ) + (L : ℝ) := by
        rw [← h1, Nat.cast_add]
      rw [h1r]; ring
    calc (2 : ℝ) ^ (M_bd + 1 - ((2 ^ r * L : ℕ) : ℝ))
        = (2 : ℝ) ^ (M_bd + 1 - (L : ℝ)) * (2 : ℝ) ^ (-(((2 ^ r - 1) * L : ℕ) : ℝ)) := by
          rw [hexp_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ (-4 : ℝ) * gMax :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hgMax_lb
            (by positivity) (by positivity)
      _ = (1 / 16 : ℝ) * gMax := by norm_num
  have hratio : avgGuessProb JI ≤ (13 / 16 : ℝ) * gMax := by linarith
  have h13_16 : (13 / 16 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hpow : ((13 / 16 : ℝ)) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 16) (by positivity)
      (by norm_num : 4 ≠ 0)).mp hpow
  have hdiff_ge : (1 / 4 : ℝ) ≤ avgMinEntropy JI - worstMinEntropy JI := by
    have hle2 : avgGuessProb JI ≤ (2 : ℝ) ^ (-(worstMinEntropy JI + 1 / 4)) := by
      calc avgGuessProb JI
          ≤ (13 / 16 : ℝ) * gMax := hratio
        _ ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-worstMinEntropy JI) :=
            mul_le_mul_of_nonneg_right h13_16 (by positivity)
        _ = (2 : ℝ) ^ (-(worstMinEntropy JI + 1 / 4)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hlog := (Real.logb_le_iff_le_rpow (by norm_num) (avgGuessProb_pos JI)).mpr hle2
    rw [avgMinEntropy_eq_neg_logb]
    linarith
  have habs_le : avgMinEntropy JI - worstMinEntropy JI ≤ C_err * δ :=
    (le_abs_self _).trans hmatch_u
  linarith

end Papers.arxiv_2510_17717
