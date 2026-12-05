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

public import Papers.arxiv_2510_17717.CombinatorialProcess
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low Information on `S_{ρ_J}` (`arxiv-2510.17717`, Claim `cl:little_info_s`)

Formalizes Claim `cl:little_info_s` (`main.tex:750-782`) of Young Kun Ko, *Unifying the Landscape
of Super-Logarithmic Dynamic Cell-Probe Lower Bounds*, together with a counterexample refuting the
literal denominator `m` in favor of the sharp denominator `|Q₁|`.

## Main results

* `Papers.arxiv_2510_17717.cl_little_info_s`:
  `E_{Z, ρ_J | E₂}[D_KL(S_{ρ_J} |_{Z, ρ_J, E₂} ‖ μS)] ≤ 5 (C + l) / |Q₁|`.
* `Papers.arxiv_2510_17717.cl_little_info_s_literal_m_counterexample`:
  disproof of the literal `5 (C + l) / m` denominator when `|Q₁| ≪ m`.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Claim `cl:little_info_s` (`main.tex:750-782`) and Literal-`m` Counterexample -/

/-- **Claim (`cl:little_info_s`, `main.tex:750-782`, sharp `|Q₁|` denominator)**:
Conditioned on `E₂` (`Pr[E₂] ≥ 9/10`) with `1 ≤ l` and `4 l ≤ |Q₁|`, the transcript `(Z, ρ_J)`
reveals at most `5 (C + l) / |Q₁|` bits of information (in KL-divergence) about `S_{ρ_J}`:
`E_{Z, ρ_J | E₂}[D_KL(S_{ρ_J} |_{Z, ρ_J, E₂} ‖ μS)] ≤ 5 (C + l) / |Q₁|`. -/
theorem cl_little_info_s {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] [Fintype τ]
    (hl1 : 1 ≤ l) (hl4 : 4 * l ≤ Q₁.card)
    (μS : PMF α) (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ)
    (M : (Fin m → α) → τ → Fin (2 ^ C))
    (E₂ : Finset (Fin m → α)) (Q₂ : (Fin m → α) → Finset (Fin m))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hE₂ : (9 / 10 : ℝ) ≤ ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal) :
    let ν := combBasePMF (by omega : l ≤ Q₁.card) hl1 μS μT hη0 hη1
    let hE₂_supp := comb_E2_support_nonempty (by omega : l ≤ Q₁.card) hl1 μS μT E₂ hη0 hη1
      (by linarith)
    let νE := ν.filter {ω | ω.1 ∈ E₂} hE₂_supp
    let Zq : CombOmega m Q₁ l α τ → ZTuple m l C α × Fin m :=
      fun ω => (zVal μT Ψ M Q₂ ω, qVal ω)
    ∑ zq, ((νE.map Zq) zq).toReal *
        klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS ≤
      5 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) := by
  classical
  intro ν hE₂_supp νE Zq
  have hlQ : l ≤ Q₁.card := by omega
  have hQ₁_pos : (0 : ℝ) < Q₁.card := Nat.cast_pos.mpr (by omega)
  -- Step 1: `Pr_ν[E₂] = ∑ sVec ∈ E₂, μSvec(sVec) ≥ 9/10`.
  have hprobE₂ : (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal =
      ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal :=
    combBasePMF_prob_E2 hlQ hl1 μS μT E₂ hη0 hη1
  have hprobE₂_ge : (9 / 10 : ℝ) ≤ (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal := by
    rw [hprobE₂]; exact hE₂
  have hprobE₂_pos : 0 < (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal := by linarith
  -- Step 2: Relate the LHS to `I_ν((Zq, E₂b); sVal)` via `mutualInfo_eq_expect_klDivBits`.
  let E2b : CombOmega m Q₁ l α τ → Bool := fun ω => decide (ω.1 ∈ E₂)
  have hkl_le_mi :
      (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal *
        (∑ zq, ((νE.map Zq) zq).toReal *
          klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS) ≤
      mutualInfo (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)) := by
    rw [mutualInfo_eq_expect_klDivBits]
    have hsnd : (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)).map Prod.snd = μS := by
      have : (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)).map Prod.snd = ν.map sVal := by
        rw [PMF.map_comp]; rfl
      rw [this]; exact combBasePMF_map_sVal hlQ hl1 μS μT hη0 hη1
    have hfst : (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)).map Prod.fst =
        ν.map fun ω => (Zq ω, E2b ω) := by rw [PMF.map_comp]; rfl
    rw [hsnd, hfst]
    conv_rhs => rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    rw [Finset.mul_sum]
    have hfalse_nn : 0 ≤ ∑ zq, ((ν.map fun ω => (Zq ω, E2b ω)) (zq, false)).toReal *
        klDivBits (conditionalSnd (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)) (zq, false)) μS := by
      refine Finset.sum_nonneg fun zq _ => ?_
      by_cases hz : (ν.map fun ω => (Zq ω, E2b ω)) (zq, false) = 0
      · simp [hz]
      refine mul_nonneg ENNReal.toReal_nonneg (klDivBits_nonneg ?_)
      have hsup := support_conditionalSnd_subset_map_snd
        (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)) (by rwa [hfst])
      rwa [hsnd] at hsup
    refine le_trans ?_ (le_add_of_nonneg_right hfalse_nn)
    refine le_of_eq (Finset.sum_congr rfl fun zq _ => ?_)
    have hE_ne : ν.toOuterMeasure {ω | ω.1 ∈ E₂} ≠ 0 := by
      intro h0; rw [h0, ENNReal.toReal_zero] at hprobE₂_pos; exact lt_irrefl 0 hprobE₂_pos
    have hE_top : ν.toOuterMeasure {ω | ω.1 ∈ E₂} ≠ ⊤ := toOuterMeasure_ne_top _ _
    have hprob_zq : ν.toOuterMeasure {ω | ω.1 ∈ E₂} * (νE.map Zq) zq =
        (ν.map fun ω => (Zq ω, E2b ω)) (zq, true) := by
      rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω => ?_
      by_cases h1 : zq = Zq ω <;> by_cases h2 : ω.1 ∈ E₂
      · dsimp only [νE]
        rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 (by simp [E2b, h2])),
          pmf_filter_apply_of_mem ν hE₂_supp h2]
        exact ENNReal.mul_div_cancel hE_ne hE_top
      · dsimp only [νE]
        simp [h1, h2, E2b, pmf_filter_apply_of_notMem ν hE₂_supp h2]
      · simp [h1]
      · simp [h1]
    rw [← mul_assoc, ← ENNReal.toReal_mul, hprob_zq]
    by_cases hz : (ν.map fun ω => (Zq ω, E2b ω)) (zq, true) = 0
    · simp [hz]
    have hzE : (νE.map Zq) zq ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprob_zq; exact hz hprob_zq.symm
    congr 2
    ext s
    have hs1 : zq ∈ ((νE.map fun ω => (Zq ω, sVal ω)).map Prod.fst).support := by
      have : (νE.map fun ω => (Zq ω, sVal ω)).map Prod.fst = νE.map Zq := by rw [PMF.map_comp]; rfl
      rwa [this]
    have hs2 : (zq, true) ∈ ((ν.map fun ω => ((Zq ω, E2b ω), sVal ω)).map Prod.fst).support := by
      rwa [hfst]
    rw [conditionalSnd_apply _ _ hs1, conditionalSnd_apply _ _ hs2, hfst]
    have hfstE : (νE.map fun ω => (Zq ω, sVal ω)).map Prod.fst = νE.map Zq := by
      rw [PMF.map_comp]; rfl
    rw [hfstE, ← hprob_zq]
    have hnum : ν.toOuterMeasure {ω | ω.1 ∈ E₂} * (νE.map fun ω => (Zq ω, sVal ω)) (zq, s) =
        (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)) ((zq, true), s) := by
      rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω => ?_
      by_cases h1 : (zq, s) = (Zq ω, sVal ω)
      · obtain ⟨hz1, hs1'⟩ := Prod.mk.inj h1
        by_cases h2 : ω.1 ∈ E₂
        · dsimp only [νE]
          rw [ite_eq_left h1, ite_eq_left (Prod.ext (Prod.ext hz1 (by simp [E2b, h2])) hs1'),
            pmf_filter_apply_of_mem ν hE₂_supp h2]
          exact ENNReal.mul_div_cancel hE_ne hE_top
        · dsimp only [νE]
          simp [hz1, hs1', h2, E2b, pmf_filter_apply_of_notMem ν hE₂_supp h2]
      · have hne : ((zq, true), s) ≠ ((Zq ω, E2b ω), sVal ω) := fun h =>
          h1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        simp [h1, hne]
    rw [← hnum, ENNReal.mul_div_mul_left _ _ hE_ne hE_top]
  -- Step 3: Split `(Zq, E2b)` into `(U, qVal)` and `V`, where `(U, qVal) ⊥ sVal`.
  let U : CombOmega m Q₁ l α τ →
      Fin l × (Fin l → Option (Fin m)) × (Fin l → Option α) := fun ω =>
    (ω.2.2.2.1,
      fun a => if a.1 < ω.2.2.2.1.1 then some (ω.2.2.1.1 a) else none,
      fun a => if a.1 < ω.2.2.2.1.1 then some (ω.1 (ω.2.2.1.1 a)) else none)
  let V : CombOmega m Q₁ l α τ →
      Fin (2 ^ C) × Bool × (Fin l → Option Bool) × (Fin l → Option Bool) := fun ω =>
    (M ω.1 ω.2.1, E2b ω,
      fun a => if a.1 < ω.2.2.2.1.1 then some (decide (ω.2.2.1.1 a ∈ Q₂ ω.1)) else none,
      fun a => if a.1 < ω.2.2.2.1.1 then some (bVal μT Ψ M ω (ω.2.2.1.1 a)) else none)
  have hmi_eq_cond :
      mutualInfo (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)) =
        condMutualInfo (ν.map fun ω => ((U ω, qVal ω), V ω, sVal ω)) := by
    let e : (ZTuple m l C α × Fin m) × Bool ≃
        ((Fin l × (Fin l → Option (Fin m)) × (Fin l → Option α)) × Fin m) ×
        (Fin (2 ^ C) × Bool × (Fin l → Option Bool) × (Fin l → Option Bool)) :=
      { toFun := fun ⟨⟨⟨msg, j, r, g, b, s⟩, q⟩, e2⟩ => (((j, r, s), q), (msg, e2, g, b))
        invFun := fun ⟨⟨⟨j, r, s⟩, q⟩, ⟨msg, e2, g, b⟩⟩ => (((msg, j, r, g, b, s), q), e2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hre : mutualInfo (ν.map fun ω => ((Zq ω, E2b ω), sVal ω)) =
        mutualInfo (ν.map fun ω => (((U ω, qVal ω), V ω), sVal ω)) := by
      rw [mutualInfo_symm, mutualInfo_symm ν _ sVal]
      have h1 := mutualInfo_map ν sVal (fun ω => (Zq ω, E2b ω))
      have h2 := mutualInfo_map ν sVal (fun ω => ((U ω, qVal ω), V ω))
      have he1 := entropy_map_eq_of_comp ν (F := fun ω => (Zq ω, E2b ω))
        (G := fun ω => ((U ω, qVal ω), V ω)) (e := e) e.injective (fun _ _ => rfl)
      have he2 := entropy_map_eq_of_comp ν (F := fun ω => (sVal ω, (Zq ω, E2b ω)))
        (G := fun ω => (sVal ω, ((U ω, qVal ω), V ω))) (e := Prod.map id e)
        (Function.injective_id.prodMap e.injective) (fun _ _ => rfl)
      linarith
    rw [hre]
    have hcr := fact_chain_rule ν V sVal (fun _ => Unit.unit) (fun ω => (U ω, qVal ω))
    have hswap : condMutualInfo (ν.map fun ω => (Unit.unit, (V ω, (U ω, qVal ω)), sVal ω)) =
        mutualInfo (ν.map fun ω => (((U ω, qVal ω), V ω), sVal ω)) := by
      rw [condMutualInfo_map, mutualInfo_map]
      have hunit : entropy (ν.map fun _ => Unit.unit) = 0 :=
        entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton
      have e1 := entropy_map_eq_of_comp ν (F := fun ω => ((U ω, qVal ω), V ω))
        (G := fun ω => (Unit.unit, (V ω, (U ω, qVal ω))))
        (e := fun p => (Unit.unit, (p.2, p.1)))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).2).1)
        (fun _ _ => rfl)
      have e2 := entropy_map_eq_of_comp ν (F := sVal) (G := fun ω => (Unit.unit, sVal ω))
        (e := fun s => (Unit.unit, s)) (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ => rfl)
      have e3 := entropy_map_eq_of_comp ν (F := fun ω => (((U ω, qVal ω), V ω), sVal ω))
        (G := fun ω => (Unit.unit, (V ω, (U ω, qVal ω)), sVal ω))
        (e := fun p => (Unit.unit, (p.1.2, p.1.1), p.2))
        (fun _ _ h => Prod.ext
          (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1)
          (Prod.mk.inj (Prod.mk.inj h).2).2)
        (fun _ _ => rfl)
      linarith
    have hcond_unit : condMutualInfo (ν.map fun ω => ((Unit.unit, (U ω, qVal ω)), V ω, sVal ω)) =
        condMutualInfo (ν.map fun ω => ((U ω, qVal ω), V ω, sVal ω)) := by
      rw [condMutualInfo_map, condMutualInfo_map]
      have e1 := entropy_map_eq_of_comp ν (F := fun ω => (U ω, qVal ω))
        (G := fun ω => (Unit.unit, (U ω, qVal ω))) (e := fun x => (Unit.unit, x))
        (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ => rfl)
      have e2 := entropy_map_eq_of_comp ν (F := fun ω => ((U ω, qVal ω), V ω))
        (G := fun ω => ((Unit.unit, (U ω, qVal ω)), V ω))
        (e := fun p => ((Unit.unit, p.1), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2) (fun _ _ => rfl)
      have e3 := entropy_map_eq_of_comp ν (F := fun ω => ((U ω, qVal ω), sVal ω))
        (G := fun ω => ((Unit.unit, (U ω, qVal ω)), sVal ω))
        (e := fun p => ((Unit.unit, p.1), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2) (fun _ _ => rfl)
      have e4 := entropy_map_eq_of_comp ν (F := fun ω => ((U ω, qVal ω), V ω, sVal ω))
        (G := fun ω => ((Unit.unit, (U ω, qVal ω)), V ω, sVal ω))
        (e := fun p => ((Unit.unit, p.1), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2) (fun _ _ => rfl)
      linarith
    have hind0 : condMutualInfo (ν.map fun ω => (Unit.unit, (U ω, qVal ω), sVal ω)) = 0 := by
      have hmi0 : condMutualInfo (ν.map fun ω => (Unit.unit, (U ω, qVal ω), sVal ω)) =
          mutualInfo (ν.map fun ω => ((U ω, qVal ω), sVal ω)) := by
        rw [condMutualInfo_map, mutualInfo_map]
        have hunit : entropy (ν.map fun _ => Unit.unit) = 0 :=
          entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton
        have e1 := entropy_map_eq_of_comp ν (F := fun ω => (U ω, qVal ω))
          (G := fun ω => (Unit.unit, (U ω, qVal ω))) (e := fun x => (Unit.unit, x))
          (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ => rfl)
        have e2 := entropy_map_eq_of_comp ν (F := sVal) (G := fun ω => (Unit.unit, sVal ω))
          (e := fun x => (Unit.unit, x)) (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ => rfl)
        have e3 := entropy_map_eq_of_comp ν (F := fun ω => ((U ω, qVal ω), sVal ω))
          (G := fun ω => (Unit.unit, (U ω, qVal ω), sVal ω))
          (e := fun p => (Unit.unit, p.1, p.2))
          (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ => rfl)
        linarith
      rw [hmi0, mutualInfo_eq_expect_klDivBits]
      have hsnd : (ν.map fun ω => ((U ω, qVal ω), sVal ω)).map Prod.snd = μS := by
        have : (ν.map fun ω => ((U ω, qVal ω), sVal ω)).map Prod.snd = ν.map sVal := by
          rw [PMF.map_comp]; rfl
        rw [this]; exact combBasePMF_map_sVal hlQ hl1 μS μT hη0 hη1
      have hfst : (ν.map fun ω => ((U ω, qVal ω), sVal ω)).map Prod.fst =
          ν.map fun ω => (U ω, qVal ω) := by rw [PMF.map_comp]; rfl
      rw [hsnd, hfst]
      refine Finset.sum_eq_zero fun ⟨⟨j, r, sp⟩, q⟩ _ => ?_
      by_cases h0 : (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) = 0
      · simp [h0]
      have hcond_eq :
          conditionalSnd (ν.map fun ω => ((U ω, qVal ω), sVal ω)) ((j, r, sp), q) = μS := by
        have hsupp : ((j, r, sp), q) ∈ (ν.map fun ω => (U ω, qVal ω)).support := h0
        rw [PMF.support_map] at hsupp
        obtain ⟨ω₀, -, hω₀⟩ := hsupp
        have hq_not_r : ∀ a : Fin l, r a ≠ some q := by
          intro a ha
          have hj_eq : ω₀.2.2.2.1 = j := (Prod.mk.inj (Prod.mk.inj hω₀).1).1
          have hr_eq : (fun a' : Fin l =>
              if a'.1 < ω₀.2.2.2.1.1 then some (ω₀.2.2.1.1 a') else none) = r :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hω₀).1).2).1
          have hq_eq : ω₀.2.2.1.1 ω₀.2.2.2.1 = q := (Prod.mk.inj hω₀).2
          rw [← hr_eq] at ha; dsimp only at ha
          split_ifs at ha with hlt
          have heq := ω₀.2.2.1.2.1 (Option.some.inj ha |>.trans hq_eq.symm)
          have : a.1 = ω₀.2.2.2.1.1 := congrArg Fin.val heq
          omega
        ext s
        rw [conditionalSnd_apply _ _ (by rwa [hfst]), hfst]
        let eS : (Fin m → α) ≃ α × ({c : Fin m // c ≠ q} → α) :=
          { toFun := fun sVec => (sVec q, fun c => sVec c.1)
            invFun := fun p c => if h : c = q then p.1 else p.2 ⟨c, h⟩
            left_inv := fun sVec => by
              funext c; dsimp only; split_ifs with h
              · subst h; rfl
              · rfl
            right_inv := fun ⟨s0, f⟩ => Prod.ext (by simp) (funext fun c => by simp [c.2]) }
        have hpi_e (s0 : α) (f : {c : Fin m // c ≠ q} → α) :
            PMF.pi (fun _ : Fin m => μS) (eS.symm (s0, f)) =
              μS s0 * ∏ c : {c : Fin m // c ≠ q}, μS (f c) := by
          rw [PMF.pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
          congr 1
          · simp [eS]
          · symm
            refine Finset.prod_bij (fun (c : {c : Fin m // c ≠ q}) _ => c.1) ?_ ?_ ?_ ?_
            · intro c _; exact Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩
            · intro c₁ _ c₂ _ h; exact Subtype.ext h
            · intro c hc; exact ⟨⟨c, (Finset.mem_erase.mp hc).1⟩, Finset.mem_univ _, rfl⟩
            · intro c _; simp [eS, c.2]
        have hind_U (s1 s2 : α) (f : {c : Fin m // c ≠ q} → α) (t : τ) (ρ : SeqEmb m Q₁ l)
            (j' : Fin l) (coin : Fin m → Bool) :
            (U (eS.symm (s1, f), t, ρ, j', coin), qVal (eS.symm (s1, f), t, ρ, j', coin)) =
              ((j, r, sp), q) ↔
            (U (eS.symm (s2, f), t, ρ, j', coin), qVal (eS.symm (s2, f), t, ρ, j', coin)) =
              ((j, r, sp), q) := by
          have hstep (sA sB : α) :
              (U (eS.symm (sA, f), t, ρ, j', coin), qVal (eS.symm (sA, f), t, ρ, j', coin)) =
                ((j, r, sp), q) →
              (U (eS.symm (sB, f), t, ρ, j', coin), qVal (eS.symm (sB, f), t, ρ, j', coin)) =
                ((j, r, sp), q) := by
            intro h
            have hj' : j' = j := (Prod.mk.inj (Prod.mk.inj h).1).1
            have hr' : (fun a => if a.1 < j'.1 then some (ρ.1 a) else none) = r :=
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1
            have hsp' : (fun a => if a.1 < j'.1 then some (eS.symm (sA, f) (ρ.1 a)) else none) =
                sp := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2
            have hq' : ρ.1 j' = q := (Prod.mk.inj h).2
            refine Prod.ext (Prod.ext hj' (Prod.ext hr' ?_)) hq'
            rw [← hsp']; funext a; dsimp only [U]
            split_ifs with ha
            · congr 1
              have hne : ρ.1 a ≠ q := fun heq =>
                hq_not_r a (by rw [← hr']; dsimp only; rw [ite_eq_left ha, heq])
              simp [eS, hne]
            · rfl
          exact ⟨hstep s1 s2, hstep s2 s1⟩
        have hnum_eq : (ν.map fun ω => ((U ω, qVal ω), sVal ω)) (((j, r, sp), q), s) =
            μS s * (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) := by
          rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
          simp only [Fintype.sum_prod_type]
          rw [← Equiv.sum_comp eS.symm, ← Equiv.sum_comp eS.symm,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single s]
          · have hfactor (s0 : α) :
                ∑ f : {c : Fin m // c ≠ q} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l,
                  ∑ coin : Fin m → Bool,
                  (if ((j, r, sp), q) =
                      (U (eS.symm (s0, f), t, ρ, j', coin), qVal (eS.symm (s0, f), t, ρ, j', coin))
                    then ν (eS.symm (s0, f), t, ρ, j', coin) else 0) =
                μS s0 * ∑ f : {c : Fin m // c ≠ q} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l,
                  ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                  (if ((j, r, sp), q) =
                      (U (eS.symm (s, f), t, ρ, j', coin), qVal (eS.symm (s, f), t, ρ, j', coin))
                    then (∏ c : {c : Fin m // c ≠ q}, μS (f c)) * μT t *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                      iidBernoulli m η hη0 hη1 coin else 0) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun t _ =>
                Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun j' _ =>
                  Finset.sum_congr rfl fun coin _ => ?_
              have hiff := hind_U s0 s f t ρ j' coin
              by_cases hcond : (U (eS.symm (s, f), t, ρ, j', coin),
                  qVal (eS.symm (s, f), t, ρ, j', coin)) = ((j, r, sp), q)
              · have hcond0 : (U (eS.symm (s0, f), t, ρ, j', coin),
                    qVal (eS.symm (s0, f), t, ρ, j', coin)) = ((j, r, sp), q) := hiff.mpr hcond
                rw [ite_eq_left hcond0.symm, ite_eq_left hcond.symm]
                dsimp only [ν]
                rw [combBasePMF_apply, hpi_e]; ring
              · have hcond0 : (U (eS.symm (s0, f), t, ρ, j', coin),
                    qVal (eS.symm (s0, f), t, ρ, j', coin)) ≠ ((j, r, sp), q) :=
                  fun h => hcond (hiff.mp h)
                rw [ite_eq_right (fun h => hcond0 h.symm), ite_eq_right (fun h => hcond h.symm),
                  mul_zero]
            have hrhs : ∑ s0 : α, ∑ f : {c : Fin m // c ≠ q} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l,
                ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                (if ((j, r, sp), q) =
                    (U (eS.symm (s0, f), t, ρ, j', coin), qVal (eS.symm (s0, f), t, ρ, j', coin))
                  then ν (eS.symm (s0, f), t, ρ, j', coin) else 0) =
                ∑ f : {c : Fin m // c ≠ q} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l,
                  ∑ coin : Fin m → Bool,
                  (if ((j, r, sp), q) =
                      (U (eS.symm (s, f), t, ρ, j', coin), qVal (eS.symm (s, f), t, ρ, j', coin))
                    then (∏ c : {c : Fin m // c ≠ q}, μS (f c)) * μT t *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                      iidBernoulli m η hη0 hη1 coin else 0) := by
              simp_rw [hfactor, ← Finset.sum_mul]
              have hsum1 : ∑ s0 : α, μS s0 = 1 := by
                have h := μS.tsum_coe; rwa [tsum_fintype] at h
              rw [hsum1, one_mul]
            refine Eq.trans (b := μS s * ∑ f : {c : Fin m // c ≠ q} → α, ∑ t : τ,
                ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                (if ((j, r, sp), q) =
                    (U (eS.symm (s, f), t, ρ, j', coin), qVal (eS.symm (s, f), t, ρ, j', coin))
                  then (∏ c : {c : Fin m // c ≠ q}, μS (f c)) * μT t *
                    (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                    iidBernoulli m η hη0 hη1 coin else 0))
              ?_ (congrArg (μS s * ·) (by convert hrhs.symm))
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun coin _ => ?_
            by_cases hcond : ((j, r, sp), q) =
                (U (eS.symm (s, f), t, ρ, j', coin), qVal (eS.symm (s, f), t, ρ, j', coin))
            · have hq_eq : qVal (eS.symm (s, f), t, ρ, j', coin) = q := (Prod.mk.inj hcond).2.symm
              have hs_eq : sVal (eS.symm (s, f), t, ρ, j', coin) = s := by
                rw [sVal_apply, hq_eq]; simp [eS]
              simp only [hcond, hs_eq, ↓reduceIte, ν, combBasePMF_apply, hpi_e]
              ring
            · have hne : (((j, r, sp), q), s) ≠
                  ((U (eS.symm (s, f), t, ρ, j', coin), qVal (eS.symm (s, f), t, ρ, j', coin)),
                    sVal (eS.symm (s, f), t, ρ, j', coin)) := fun h => hcond (Prod.mk.inj h).1
              rw [ite_eq_right hne, ite_eq_right hcond, mul_zero]
          · intro s0 _ hne
            refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun t _ =>
              Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun j' _ =>
                Finset.sum_eq_zero fun coin _ => ?_
            have hne' : (((j, r, sp), q), s) ≠
                ((U (eS.symm (s0, f), t, ρ, j', coin), qVal (eS.symm (s0, f), t, ρ, j', coin)),
                  sVal (eS.symm (s0, f), t, ρ, j', coin)) := by
              intro h
              have hq_eq : qVal (eS.symm (s0, f), t, ρ, j', coin) = q :=
                (Prod.mk.inj (Prod.mk.inj h).1).2.symm
              have hs_eq : sVal (eS.symm (s0, f), t, ρ, j', coin) = s := (Prod.mk.inj h).2.symm
              have hs_eq' : s0 = s := by
                rw [sVal_apply, hq_eq] at hs_eq
                simpa [eS] using hs_eq
              exact hne hs_eq'
            rw [ite_eq_right hne']
          · intro h; exact absurd (Finset.mem_univ s) h
        rw [hnum_eq, ENNReal.mul_div_cancel_right h0 (PMF.apply_ne_top _ _)]
      rw [hcond_eq]
      have hkl0 : klDivBits μS μS = 0 := by
        rw [klDivBits_eq_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : (μS a).toReal = 0
        · simp [ha]
        · rw [div_self ha, Real.logb_one, mul_zero]
      rw [hkl0, mul_zero]
    linarith
  -- Step 4: Bound `I_ν(V; sVal | U, qVal) ≤ 4 (C + l) / |Q₁|` fiberwise over `U = (j, r, sp)`.
  have hmi_ub : condMutualInfo (ν.map fun ω => ((U ω, qVal ω), V ω, sVal ω)) ≤
      4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) := by
    rw [condMutualInfo_eq_expect_mutualInfo, Fintype.sum_prod_type]
    have hperU (u : Fin l × (Fin l → Option (Fin m)) × (Fin l → Option α)) :
        ∑ q : Fin m, ((ν.map fun ω => (U ω, qVal ω)) (u, q)).toReal *
          mutualInfo ((conditionalSnd (ν.map fun ω => ((U ω, qVal ω), ω)) (u, q)).map
            fun ω => (V ω, sVal ω)) ≤
        ((ν.map U) u).toReal * (4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) := by
      by_cases hu : (ν.map U) u = 0
      · have h0 : ∀ q, (ν.map fun ω => (U ω, qVal ω)) (u, q) = 0 := fun q => by
          have hle : (ν.map fun ω => (U ω, qVal ω)) (u, q) ≤ (ν.map U) u := by
            have : ν.map U = (ν.map fun ω => (U ω, qVal ω)).map Prod.fst := by
              rw [PMF.map_comp]; rfl
            rw [this]; exact le_map_apply _ Prod.fst (u, q)
          exact le_antisymm (hu ▸ hle) bot_le
        simp [hu, h0]
      rcases u with ⟨j, r, sp⟩
      have hreal : ∃ ρ₀ : SeqEmb m Q₁ l,
          (fun a => if a.1 < j.1 then some (ρ₀.1 a) else none) = r := by
        have hsupp : (j, r, sp) ∈ (ν.map U).support := hu
        rw [PMF.support_map] at hsupp
        obtain ⟨ω₀, -, hω₀⟩ := hsupp
        have hj0 : ω₀.2.2.2.1 = j := (Prod.mk.inj hω₀).1
        have hr0 := (Prod.mk.inj (Prod.mk.inj hω₀).2).1
        exact ⟨ω₀.2.2.1, by simpa [hj0] using hr0⟩
      obtain ⟨hrem_card, hrem_unif⟩ := seqEmb_prefix_uniform j r hreal
      set Rem := remSet Q₁ r
      have hRem_ge : (3 / 4 : ℝ) * (Q₁.card : ℝ) ≤ (Rem.card : ℝ) := by
        rw [hrem_card]
        have hjlt : j.1 < l := j.2
        have hcast : ((Q₁.card - j.1 : ℕ) : ℝ) = (Q₁.card : ℝ) - (j.1 : ℝ) :=
          Nat.cast_sub (by omega)
        rw [hcast]
        have hjr : (j.1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjlt.le
        have h4l : 4 * (l : ℝ) ≤ (Q₁.card : ℝ) := by exact_mod_cast hl4
        linarith
      have hRem_pos : 0 < Rem.card := by
        have : (0 : ℝ) < Rem.card := by linarith
        exact_mod_cast this
      set νu := conditionalSnd (ν.map fun ω => (U ω, ω)) (j, r, sp)
      have hnotRem (q : Fin m) (hq : q ∉ Rem) :
          (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases heq : ((j, r, sp), q) = (U ω, qVal ω)
        · exfalso; apply hq
          have hr_eq : (fun a => if a.1 < ω.2.2.2.1.1 then some (ω.2.2.1.1 a) else none) = r :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).1).2).1.symm
          have hq_eq : ω.2.2.1.1 ω.2.2.2.1 = q := (Prod.mk.inj heq).2.symm
          refine Finset.mem_filter.mpr ⟨hq_eq ▸ ω.2.2.1.2.2 _, fun a ha => ?_⟩
          rw [← hr_eq] at ha; dsimp only at ha
          split_ifs at ha with hlt
          have heq' := ω.2.2.1.2.1 (Option.some.inj ha |>.trans hq_eq.symm)
          have : a.1 = ω.2.2.2.1.1 := congrArg Fin.val heq'
          omega
        · simp [heq]
      have hq_indep (q : Fin m) (hq : q ∈ Rem) :
          (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) =
            (ν.map U) (j, r, sp) / (Rem.card : ℝ≥0∞) ∧
          (conditionalSnd (ν.map fun ω => ((U ω, qVal ω), ω)) ((j, r, sp), q)).map
              (fun ω => (V ω, sVal ω)) =
            νu.map fun ω => (V ω, ω.1 q) := by
        set fibCard : ℕ := (Finset.univ.filter fun ρ : SeqEmb m Q₁ l =>
          (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r ∧ ρ.1 j = q).card
        have htot_fib : (Finset.univ.filter fun ρ : SeqEmb m Q₁ l =>
            (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r).card =
            Rem.card * fibCard := by
          have hpart : (Finset.univ.filter fun ρ : SeqEmb m Q₁ l =>
              (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r) =
            Rem.biUnion (fun q' => Finset.univ.filter fun ρ : SeqEmb m Q₁ l =>
              (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r ∧ ρ.1 j = q') := by
            ext ρ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            constructor
            · intro hpr
              refine ⟨ρ.1 j, ?_, hpr, rfl⟩
              refine Finset.mem_filter.mpr ⟨ρ.2.2 j, fun a ha => ?_⟩
              rw [← hpr] at ha; dsimp only at ha; split_ifs at ha with hlt
              have := congrArg Fin.val (ρ.2.1 (Option.some.inj ha)); omega
            · rintro ⟨_, _, hpr, _⟩; exact hpr
          rw [hpart, Finset.card_biUnion]
          · calc ∑ q' ∈ Rem, (Finset.univ.filter fun ρ : SeqEmb m Q₁ l =>
                    (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r ∧ ρ.1 j = q').card
                = ∑ _q' ∈ Rem, fibCard :=
                  Finset.sum_congr rfl fun q' hq' => hrem_unif q' hq' q hq
              _ = Rem.card * fibCard := by rw [Finset.sum_const, smul_eq_mul]
          · intro q₁ _ q₂ _ hne
            exact Finset.disjoint_left.mpr fun ρ h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        have hratio_pred (P : (Fin m → α) → τ → (Fin m → Bool) → Prop)
            [DecidablePred (fun x : (Fin m → α) × τ × (Fin m → Bool) => P x.1 x.2.1 x.2.2)] :
            (Rem.card : ℝ≥0∞) *
              (∑ ω : CombOmega m Q₁ l α τ,
                if U ω = (j, r, sp) ∧ qVal ω = q ∧ P ω.1 ω.2.1 ω.2.2.2.2 then ν ω else 0) =
            ∑ ω : CombOmega m Q₁ l α τ,
              if U ω = (j, r, sp) ∧ P ω.1 ω.2.1 ω.2.2.2.2 then ν ω else 0 := by
          have hlhs :
              ∑ ω : CombOmega m Q₁ l α τ,
                (if U ω = (j, r, sp) ∧ qVal ω = q ∧ P ω.1 ω.2.1 ω.2.2.2.2 then ν ω else 0) =
              (fibCard : ℝ≥0∞) *
                ∑ sVec : Fin m → α, ∑ t : τ, ∑ coin : Fin m → Bool,
                  if (fun a => (r a).map sVec) = sp ∧ P sVec t coin then
                    PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                      iidBernoulli m η hη0 hη1 coin else 0 := by
            simp only [Fintype.sum_prod_type]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sVec _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            have hswap : ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                  (if U (sVec, t, ρ, j', coin) = (j, r, sp) ∧
                      qVal (sVec, t, ρ, j', coin) = q ∧ P sVec t coin
                    then ν (sVec, t, ρ, j', coin) else 0) =
                ∑ coin : Fin m → Bool, ∑ ρ : SeqEmb m Q₁ l,
                  (if U (sVec, t, ρ, j, coin) = (j, r, sp) ∧
                      qVal (sVec, t, ρ, j, coin) = q ∧ P sVec t coin
                    then ν (sVec, t, ρ, j, coin) else 0) := by
              have h1 : ∀ ρ, ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                    (if U (sVec, t, ρ, j', coin) = (j, r, sp) ∧
                        qVal (sVec, t, ρ, j', coin) = q ∧ P sVec t coin
                      then ν (sVec, t, ρ, j', coin) else 0) =
                  ∑ coin : Fin m → Bool,
                    (if U (sVec, t, ρ, j, coin) = (j, r, sp) ∧
                        qVal (sVec, t, ρ, j, coin) = q ∧ P sVec t coin
                      then ν (sVec, t, ρ, j, coin) else 0) := fun ρ => by
                rw [Finset.sum_eq_single j]
                · intro j' _ hne
                  refine Finset.sum_eq_zero fun coin _ => by
                    rw [ite_eq_right (fun h => hne (Prod.mk.inj h.1).1)]
                · intro h; exact absurd (Finset.mem_univ j) h
              simp_rw [h1]; exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun coin _ => ?_
            by_cases hcond : (fun a => (r a).map sVec) = sp ∧ P sVec t coin
            · rw [ite_eq_left hcond]
              have hiff (ρ : SeqEmb m Q₁ l) :
                  (U (sVec, t, ρ, j, coin) = (j, r, sp) ∧
                    qVal (sVec, t, ρ, j, coin) = q ∧ P sVec t coin) ↔
                  ((fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r ∧ ρ.1 j = q) := by
                constructor
                · rintro ⟨hU, hq', _⟩; exact ⟨(Prod.mk.inj (Prod.mk.inj hU).2).1, hq'⟩
                · rintro ⟨hr', hq'⟩
                  refine ⟨Prod.ext rfl (Prod.ext hr' ?_), hq', hcond.2⟩
                  rw [← hcond.1, ← hr']; funext a; dsimp only [U]; split_ifs <;> rfl
              simp_rw [hiff, ν, combBasePMF_apply]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            · rw [ite_eq_right hcond, mul_zero]
              refine Finset.sum_eq_zero fun ρ _ => ?_
              rw [ite_eq_right]; intro h
              apply hcond
              have hr' : (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r :=
                (Prod.mk.inj (Prod.mk.inj h.1).2).1
              have hsp' : (fun a => if a.1 < j.1 then some (sVec (ρ.1 a)) else none) = sp :=
                (Prod.mk.inj (Prod.mk.inj h.1).2).2
              refine ⟨?_, h.2.2⟩
              rw [← hsp', ← hr']; funext a; dsimp only; split_ifs <;> rfl
          have hrhs :
              ∑ ω : CombOmega m Q₁ l α τ,
                (if U ω = (j, r, sp) ∧ P ω.1 ω.2.1 ω.2.2.2.2 then ν ω else 0) =
              ((Rem.card * fibCard : ℕ) : ℝ≥0∞) *
                ∑ sVec : Fin m → α, ∑ t : τ, ∑ coin : Fin m → Bool,
                  if (fun a => (r a).map sVec) = sp ∧ P sVec t coin then
                    PMF.pi (fun _ : Fin m => μS) sVec * μT t *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                      iidBernoulli m η hη0 hη1 coin else 0 := by
            simp only [Fintype.sum_prod_type]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sVec _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            have hswap : ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                  (if U (sVec, t, ρ, j', coin) = (j, r, sp) ∧ P sVec t coin
                    then ν (sVec, t, ρ, j', coin) else 0) =
                ∑ coin : Fin m → Bool, ∑ ρ : SeqEmb m Q₁ l,
                  (if U (sVec, t, ρ, j, coin) = (j, r, sp) ∧ P sVec t coin
                    then ν (sVec, t, ρ, j, coin) else 0) := by
              have h1 : ∀ ρ, ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                    (if U (sVec, t, ρ, j', coin) = (j, r, sp) ∧ P sVec t coin
                      then ν (sVec, t, ρ, j', coin) else 0) =
                  ∑ coin : Fin m → Bool,
                    (if U (sVec, t, ρ, j, coin) = (j, r, sp) ∧ P sVec t coin
                      then ν (sVec, t, ρ, j, coin) else 0) := fun ρ => by
                rw [Finset.sum_eq_single j]
                · intro j' _ hne
                  refine Finset.sum_eq_zero fun coin _ => by
                    rw [ite_eq_right (fun h => hne (Prod.mk.inj h.1).1)]
                · intro h; exact absurd (Finset.mem_univ j) h
              simp_rw [h1]; exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun coin _ => ?_
            by_cases hcond : (fun a => (r a).map sVec) = sp ∧ P sVec t coin
            · rw [ite_eq_left hcond]
              have hiff (ρ : SeqEmb m Q₁ l) :
                  (U (sVec, t, ρ, j, coin) = (j, r, sp) ∧ P sVec t coin) ↔
                  ((fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r) := by
                constructor
                · rintro ⟨hU, _⟩; exact (Prod.mk.inj (Prod.mk.inj hU).2).1
                · intro hr'
                  refine ⟨Prod.ext rfl (Prod.ext hr' ?_), hcond.2⟩
                  rw [← hcond.1, ← hr']; funext a; dsimp only [U]; split_ifs <;> rfl
              simp_rw [hiff, ν, combBasePMF_apply]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, htot_fib]
            · rw [ite_eq_right hcond, mul_zero]
              refine Finset.sum_eq_zero fun ρ _ => ?_
              rw [ite_eq_right]; intro h
              apply hcond
              have hr' : (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r :=
                (Prod.mk.inj (Prod.mk.inj h.1).2).1
              have hsp' : (fun a => if a.1 < j.1 then some (sVec (ρ.1 a)) else none) = sp :=
                (Prod.mk.inj (Prod.mk.inj h.1).2).2
              refine ⟨?_, h.2⟩
              rw [← hsp', ← hr']; funext a; dsimp only; split_ifs <;> rfl
          rw [hlhs, hrhs, Nat.cast_mul, mul_assoc]
        have hRem_ne : (Rem.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hRem_pos.ne'
        have hprob_eq : (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) =
            (ν.map U) (j, r, sp) / (Rem.card : ℝ≥0∞) := by
          have hr1 := hratio_pred (fun _ _ _ => True)
          have hl1' : ∑ ω : CombOmega m Q₁ l α τ,
                (if U ω = (j, r, sp) ∧ qVal ω = q ∧ True then ν ω else 0) =
              (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_congr rfl fun ω _ => by
              by_cases h : U ω = (j, r, sp) ∧ qVal ω = q
              · simp [h]
              · have hne : ((j, r, sp), q) ≠ (U ω, qVal ω) := fun he =>
                  h ⟨(Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
                rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), ite_eq_right hne]
          have hr1' : ∑ ω : CombOmega m Q₁ l α τ,
                (if U ω = (j, r, sp) ∧ True then ν ω else 0) =
              (ν.map U) (j, r, sp) := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h : U ω = (j, r, sp)
            · simp [h]
            · simp [h, Ne.symm h]
          have hr1'' : (Rem.card : ℝ≥0∞) * (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) =
              (ν.map U) (j, r, sp) := by
            rw [← hl1', ← hr1']
            convert hr1
          rw [← hr1'', mul_comm (Rem.card : ℝ≥0∞),
            ENNReal.mul_div_cancel_right hRem_ne (ENNReal.natCast_ne_top _)]
        refine ⟨hprob_eq, ?_⟩
        ext ⟨v, s⟩
        have hUq_ne : (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) ≠ 0 := by
          rw [hprob_eq]; exact ENNReal.div_ne_zero.mpr ⟨hu, ENNReal.natCast_ne_top _⟩
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        simp_rw [conditionalSnd_map_prodMk_apply ν (fun ω => (U ω, qVal ω)) hUq_ne,
          νu, conditionalSnd_map_prodMk_apply ν U hu]
        let Vof (sVec : Fin m → α) (t : τ) (coin : Fin m → Bool) :
            Fin (2 ^ C) × Bool × (Fin l → Option Bool) × (Fin l → Option Bool) :=
          (M sVec t, decide (sVec ∈ E₂),
            fun a => (r a).map (fun q' => decide (q' ∈ Q₂ sVec)),
            fun a => (r a).map (fun q' => xor (optGuess μT Ψ M sVec (M sVec t) q') (coin q')))
        have hVof_eq (ω : CombOmega m Q₁ l α τ) (hU : U ω = (j, r, sp)) :
            V ω = Vof ω.1 ω.2.1 ω.2.2.2.2 := by
          have hr_eq : (fun a => if a.1 < ω.2.2.2.1.1 then some (ω.2.2.1.1 a) else none) = r :=
            (Prod.mk.inj (Prod.mk.inj hU).2).1
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
            (dsimp only [V, Vof]; rw [← hr_eq]; funext a; dsimp only; split_ifs <;> rfl)
        have hnum_lhs :
            ∑ ω : CombOmega m Q₁ l α τ,
              (if (v, s) = (V ω, sVal ω) then
                (if (U ω, qVal ω) = ((j, r, sp), q) then ν ω else 0) /
                  (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) else 0) =
            (∑ ω : CombOmega m Q₁ l α τ,
              if U ω = (j, r, sp) ∧ qVal ω = q ∧ (Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s)
              then ν ω else 0) / (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) := by
          rw [ENNReal.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hU : U ω = (j, r, sp) ∧ qVal ω = q
          · have hV : V ω = Vof ω.1 ω.2.1 ω.2.2.2.2 := hVof_eq ω hU.1
            have hs' : sVal ω = ω.1 q := by rw [sVal_apply, hU.2]
            by_cases hvs : Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s
            · simp [hU, hV, hs', hvs]
            · have hne : (v, s) ≠ (V ω, sVal ω) := fun h =>
                hvs ⟨hV ▸ (Prod.mk.inj h).1.symm, hs' ▸ (Prod.mk.inj h).2.symm⟩
              simp [hU, hvs, hne]
          · have hne : (U ω, qVal ω) ≠ ((j, r, sp), q) := fun h =>
              hU ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
            conv_rhs => rw [ite_eq_right (fun h => hU ⟨h.1, h.2.1⟩), ENNReal.zero_div]
            rw [ite_eq_right hne, ENNReal.zero_div]
            simp
        have hnum_rhs :
            ∑ ω : CombOmega m Q₁ l α τ,
              (if (v, s) = (V ω, ω.1 q) then
                (if U ω = (j, r, sp) then ν ω else 0) / (ν.map U) (j, r, sp) else 0) =
            (∑ ω : CombOmega m Q₁ l α τ,
              if U ω = (j, r, sp) ∧ (Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s)
              then ν ω else 0) / (ν.map U) (j, r, sp) := by
          rw [ENNReal.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hU : U ω = (j, r, sp)
          · have hV : V ω = Vof ω.1 ω.2.1 ω.2.2.2.2 := hVof_eq ω hU
            by_cases hvs : Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s
            · simp [hU, hV, hvs]
            · have hne : (v, s) ≠ (V ω, ω.1 q) := fun h =>
                hvs ⟨hV ▸ (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
              simp [hU, hvs, hne]
          · conv_rhs => rw [ite_eq_right (fun h => hU h.1), ENNReal.zero_div]
            rw [ite_eq_right hU, ENNReal.zero_div]
            simp
        have hr2 := hratio_pred (fun sVec t coin => Vof sVec t coin = v ∧ sVec q = s)
        have hr2' : (Rem.card : ℝ≥0∞) *
              (∑ ω : CombOmega m Q₁ l α τ,
                if U ω = (j, r, sp) ∧ qVal ω = q ∧ (Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s)
                then ν ω else 0) =
            ∑ ω : CombOmega m Q₁ l α τ,
              if U ω = (j, r, sp) ∧ (Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s)
              then ν ω else 0 := by convert hr2
        calc _ = (∑ ω : CombOmega m Q₁ l α τ,
                if U ω = (j, r, sp) ∧ qVal ω = q ∧ (Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s)
                then ν ω else 0) / (ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q) := by
                convert hnum_lhs
          _ = (∑ ω : CombOmega m Q₁ l α τ,
                if U ω = (j, r, sp) ∧ (Vof ω.1 ω.2.1 ω.2.2.2.2 = v ∧ ω.1 q = s)
                then ν ω else 0) / (ν.map U) (j, r, sp) := by
                rw [hprob_eq, ← hr2', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
                  ENNReal.mul_inv (Or.inl hu) (Or.inl (PMF.apply_ne_top _ _)), inv_inv]
                ring
          _ = _ := by convert hnum_rhs.symm
      have hcollapse :
          ∑ q : Fin m, ((ν.map fun ω => (U ω, qVal ω)) ((j, r, sp), q)).toReal *
            mutualInfo ((conditionalSnd (ν.map fun ω => ((U ω, qVal ω), ω)) ((j, r, sp), q)).map
              fun ω => (V ω, sVal ω)) =
          ((ν.map U) (j, r, sp)).toReal * ((Rem.card : ℝ)⁻¹ *
            ∑ q ∈ Rem, mutualInfo (νu.map fun ω => (ω.1 q, V ω))) := by
        rw [← Finset.sum_subset (Finset.subset_univ Rem)]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨hpq, hcq⟩ := hq_indep q hq
          rw [hpq, hcq, ENNReal.toReal_div, ENNReal.toReal_natCast, div_eq_mul_inv,
            mutualInfo_symm νu V (fun ω => ω.1 q)]
          ring
        · intro q _ hq; rw [hnotRem q hq, ENNReal.toReal_zero, zero_mul]
      rw [hcollapse]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let eRem : Fin Rem.card ≃ Rem := (Fintype.equivFinOfCardEq (Fintype.card_coe Rem)).symm
      let sRemOf : CombOmega m Q₁ l α τ → (Fin Rem.card → α) := fun ω i => ω.1 (eRem i).1
      have hrem_pi : νu.map sRemOf = PMF.pi (fun _ : Fin Rem.card => μS) := by
        let eSplit : (Fin m → α) ≃ (Fin Rem.card → α) × ({c : Fin m // c ∉ Rem} → α) :=
          { toFun := fun sVec => (fun i => sVec (eRem i).1, fun c => sVec c.1)
            invFun := fun p c => if h : c ∈ Rem then p.1 (eRem.symm ⟨c, h⟩) else p.2 ⟨c, h⟩
            left_inv := fun sVec => by
              funext c; dsimp only; split_ifs with h
              · simp
              · rfl
            right_inv := fun ⟨f, g⟩ =>
              Prod.ext (funext fun i => by simp [(eRem i).2]) (funext fun c => by simp [c.2]) }
        have hpi_split (f : Fin Rem.card → α) (g : {c : Fin m // c ∉ Rem} → α) :
            PMF.pi (fun _ : Fin m => μS) (eSplit.symm (f, g)) =
              PMF.pi (fun _ : Fin Rem.card => μS) f * ∏ c : {c : Fin m // c ∉ Rem}, μS (g c) := by
          rw [PMF.pi_apply, PMF.pi_apply, ← Finset.prod_mul_prod_compl Rem]
          congr 1
          · symm
            refine Finset.prod_bij (fun i _ => (eRem i).1) ?_ ?_ ?_ ?_
            · intro i _; exact (eRem i).2
            · intro i₁ _ i₂ _ h; exact eRem.injective (Subtype.ext h)
            · intro c hc; exact ⟨eRem.symm ⟨c, hc⟩, Finset.mem_univ _, by simp⟩
            · intro i _; simp [eSplit, (eRem i).2]
          · symm
            refine Finset.prod_bij (fun c _ => c.1) ?_ ?_ ?_ ?_
            · intro c _; exact Finset.mem_compl.mpr c.2
            · intro c₁ _ c₂ _ h; exact Subtype.ext h
            · intro c hc; exact ⟨⟨c, Finset.mem_compl.mp hc⟩, Finset.mem_univ _, rfl⟩
            · intro c _; simp [eSplit, c.2]
        have hind_U_split (f₁ f₂ : Fin Rem.card → α) (g : {c : Fin m // c ∉ Rem} → α)
            (t : τ) (ρ : SeqEmb m Q₁ l) (j' : Fin l) (coin : Fin m → Bool) :
            U (eSplit.symm (f₁, g), t, ρ, j', coin) = (j, r, sp) ↔
            U (eSplit.symm (f₂, g), t, ρ, j', coin) = (j, r, sp) := by
          have hstep (fA fB : Fin Rem.card → α) :
              U (eSplit.symm (fA, g), t, ρ, j', coin) = (j, r, sp) →
              U (eSplit.symm (fB, g), t, ρ, j', coin) = (j, r, sp) := by
            intro h
            have hj' : j' = j := (Prod.mk.inj h).1
            have hr' : (fun a => if a.1 < j'.1 then some (ρ.1 a) else none) = r :=
              (Prod.mk.inj (Prod.mk.inj h).2).1
            have hsp' : (fun a => if a.1 < j'.1 then some (eSplit.symm (fA, g) (ρ.1 a)) else none) =
                sp := (Prod.mk.inj (Prod.mk.inj h).2).2
            refine Prod.ext hj' (Prod.ext hr' ?_)
            rw [← hsp']; funext a; dsimp only [U]
            split_ifs with ha
            · congr 1
              have hnot : ρ.1 a ∉ Rem := fun hmem =>
                (Finset.mem_filter.mp hmem).2 a (by rw [← hr']; dsimp only; rw [ite_eq_left ha])
              simp [eSplit, hnot]
            · rfl
          exact ⟨hstep f₁ f₂, hstep f₂ f₁⟩
        ext f0
        rw [PMF.map_apply, tsum_fintype]
        simp_rw [νu, conditionalSnd_map_prodMk_apply ν U hu]
        have hnum : (∑ ω : CombOmega m Q₁ l α τ,
              if f0 = sRemOf ω then (if U ω = (j, r, sp) then ν ω else 0) / (ν.map U) (j, r, sp)
              else 0) =
            (∑ ω : CombOmega m Q₁ l α τ, if U ω = (j, r, sp) ∧ sRemOf ω = f0 then ν ω else 0) /
              (ν.map U) (j, r, sp) := by
          rw [ENNReal.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by
            by_cases h1 : U ω = (j, r, sp) <;> by_cases h2 : f0 = sRemOf ω <;>
              simp [h1, h2, eq_comm]
        rw [hnum]
        have hfact : (∑ ω : CombOmega m Q₁ l α τ,
              if U ω = (j, r, sp) ∧ sRemOf ω = f0 then ν ω else 0) =
            PMF.pi (fun _ : Fin Rem.card => μS) f0 * (ν.map U) (j, r, sp) := by
          rw [PMF.map_apply, tsum_fintype]
          simp only [Fintype.sum_prod_type]
          rw [← Equiv.sum_comp eSplit.symm, ← Equiv.sum_comp eSplit.symm,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single f0]
          · have hper (f : Fin Rem.card → α) :
                ∑ g : {c : Fin m // c ∉ Rem} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l,
                  ∑ coin : Fin m → Bool,
                  (if (j, r, sp) = U (eSplit.symm (f, g), t, ρ, j', coin)
                    then ν (eSplit.symm (f, g), t, ρ, j', coin) else 0) =
                PMF.pi (fun _ : Fin Rem.card => μS) f *
                  ∑ g : {c : Fin m // c ∉ Rem} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l,
                    ∑ coin : Fin m → Bool,
                    (if (j, r, sp) = U (eSplit.symm (f0, g), t, ρ, j', coin)
                      then (∏ c : {c : Fin m // c ∉ Rem}, μS (g c)) * μT t *
                        (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                        iidBernoulli m η hη0 hη1 coin else 0) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun t _ =>
                Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun j' _ =>
                  Finset.sum_congr rfl fun coin _ => ?_
              have hiff := hind_U_split f f0 g t ρ j' coin
              by_cases hc : U (eSplit.symm (f0, g), t, ρ, j', coin) = (j, r, sp)
              · have hc' : U (eSplit.symm (f, g), t, ρ, j', coin) = (j, r, sp) := hiff.mpr hc
                rw [ite_eq_left hc'.symm, ite_eq_left hc.symm]
                dsimp only [ν]
                rw [combBasePMF_apply, hpi_split]; ring
              · have hc' : U (eSplit.symm (f, g), t, ρ, j', coin) ≠ (j, r, sp) :=
                  fun h => hc (hiff.mp h)
                rw [ite_eq_right (fun h => hc' h.symm), ite_eq_right (fun h => hc h.symm), mul_zero]
            have hrhs : ∑ f : Fin Rem.card → α, ∑ g : {c : Fin m // c ∉ Rem} → α, ∑ t : τ,
                ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l, ∑ coin : Fin m → Bool,
                (if (j, r, sp) = U (eSplit.symm (f, g), t, ρ, j', coin)
                  then ν (eSplit.symm (f, g), t, ρ, j', coin) else 0) =
                ∑ g : {c : Fin m // c ∉ Rem} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l,
                  ∑ coin : Fin m → Bool,
                  (if (j, r, sp) = U (eSplit.symm (f0, g), t, ρ, j', coin)
                    then (∏ c : {c : Fin m // c ∉ Rem}, μS (g c)) * μT t *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                      iidBernoulli m η hη0 hη1 coin else 0) := by
              simp_rw [hper, ← Finset.sum_mul]
              have hsum1 : ∑ f : Fin Rem.card → α, PMF.pi (fun _ : Fin Rem.card => μS) f = 1 := by
                have h := (PMF.pi (fun _ : Fin Rem.card => μS)).tsum_coe
                rwa [tsum_fintype] at h
              rw [hsum1, one_mul]
            refine Eq.trans (b := PMF.pi (fun _ : Fin Rem.card => μS) f0 *
                ∑ g : {c : Fin m // c ∉ Rem} → α, ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l, ∑ j' : Fin l,
                  ∑ coin : Fin m → Bool,
                  (if (j, r, sp) = U (eSplit.symm (f0, g), t, ρ, j', coin)
                    then (∏ c : {c : Fin m // c ∉ Rem}, μS (g c)) * μT t *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                      iidBernoulli m η hη0 hη1 coin else 0))
              ?_ (congrArg (PMF.pi (fun _ : Fin Rem.card => μS) f0 * ·) (by convert hrhs.symm))
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun coin _ => ?_
            have hsrem : sRemOf (eSplit.symm (f0, g), t, ρ, j', coin) = f0 := by
              funext i; dsimp only [sRemOf, eSplit]; simp [(eRem i).2]
            by_cases hc : U (eSplit.symm (f0, g), t, ρ, j', coin) = (j, r, sp)
            · rw [ite_eq_left ⟨hc, hsrem⟩, ite_eq_left hc.symm]
              dsimp only [ν]
              rw [combBasePMF_apply, hpi_split]; ring
            · rw [ite_eq_right (fun h => hc h.1), ite_eq_right (fun h => hc h.symm), mul_zero]
          · intro f _ hne
            refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun t _ =>
              Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun j' _ =>
                Finset.sum_eq_zero fun coin _ => ?_
            have hsrem : sRemOf (eSplit.symm (f, g), t, ρ, j', coin) = f := by
              funext i; dsimp only [sRemOf, eSplit]; simp [(eRem i).2]
            rw [ite_eq_right (fun h => hne (hsrem ▸ h.2))]
          · intro h; exact absurd (Finset.mem_univ f0) h
        rw [hfact, ENNReal.mul_div_cancel_right hu (PMF.apply_ne_top _ _)]
      set J := νu.map fun ω => (sRemOf ω, V ω)
      have hJ_bind : J = (PMF.pi fun _ : Fin Rem.card => μS).bind fun x =>
          (conditionalSnd J x).map (x, ·) := by
        ext ⟨x, v⟩
        have hfstJ : J.map Prod.fst = PMF.pi (fun _ : Fin Rem.card => μS) := by
          have : J.map Prod.fst = νu.map sRemOf := by dsimp only [J]; rw [PMF.map_comp]; rfl
          rw [this, hrem_pi]
        have hmap (x' : Fin Rem.card → α) :
            ((conditionalSnd J x').map (x', ·)) (x, v) =
              if x = x' then conditionalSnd J x' v else 0 := by
          rw [PMF.map_apply, tsum_fintype]
          by_cases hx : x = x'
          · subst hx
            rw [ite_eq_left rfl, Finset.sum_eq_single v]
            · simp
            · intro v' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ v) h
          · rw [ite_eq_right hx]
            refine Finset.sum_eq_zero fun v' _ => by
              have : (x, v) ≠ (x', v') := fun h => hx (Prod.mk.inj h).1
              simp [this]
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
        · rw [hmap x, ite_eq_left rfl, ← hfstJ, marginal_mul_conditionalSnd]
        · intro x' _ hne; rw [hmap x', ite_eq_right hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ x) h
      have hds := sum_mutualInfo_le_of_indep (fun _ : Fin Rem.card => μS)
        (fun x => conditionalSnd J x)
      rw [← hJ_bind] at hds
      have hsum_eq : ∑ q ∈ Rem, mutualInfo (νu.map fun ω => (ω.1 q, V ω)) =
          ∑ k : Fin Rem.card, mutualInfo (J.map fun sv => (sv.1 k, sv.2)) := by
        symm
        refine Finset.sum_bij (fun k _ => (eRem k).1) ?_ ?_ ?_ ?_
        · intro k _; exact (eRem k).2
        · intro k₁ _ k₂ _ h; exact eRem.injective (Subtype.ext h)
        · intro q hq; exact ⟨eRem.symm ⟨q, hq⟩, Finset.mem_univ _, by simp⟩
        · intro k _
          congr 1; dsimp only [J]; rw [PMF.map_comp]; rfl
      have hmi_le_ent : mutualInfo J ≤ (C : ℝ) + 2 * (l : ℝ) + 1 := by
        have h1 : mutualInfo J ≤ entropy (νu.map V) := by
          have hm := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy J
          have hsndJ : J.map Prod.snd = νu.map V := by dsimp only [J]; rw [PMF.map_comp]; rfl
          have hnn := conditionalEntropy_nonneg J
          rw [hsndJ] at hm
          linarith
        let compV : Fin (2 ^ C) × Bool × (Fin l → Option Bool) × (Fin l → Option Bool) →
            Fin (2 ^ C) × Bool × (Fin j.1 → Bool) × (Fin j.1 → Bool) := fun v =>
          (v.1, v.2.1,
            fun a => (v.2.2.1 ⟨a.1, lt_trans a.2 j.2⟩).getD false,
            fun a => (v.2.2.2 ⟨a.1, lt_trans a.2 j.2⟩).getD false)
        have hent_eq : entropy (νu.map V) = entropy ((νu.map V).map compV) := by
          let decompV : Fin (2 ^ C) × Bool × (Fin j.1 → Bool) × (Fin j.1 → Bool) →
              Fin (2 ^ C) × Bool × (Fin l → Option Bool) × (Fin l → Option Bool) := fun c =>
            (c.1, c.2.1,
              fun a => if h : a.1 < j.1 then some (c.2.2.1 ⟨a.1, h⟩) else none,
              fun a => if h : a.1 < j.1 then some (c.2.2.2 ⟨a.1, h⟩) else none)
          have hdecomp_inj : Function.Injective decompV := by
            rintro ⟨m1, e1, g1, b1⟩ ⟨m2, e2, g2, b2⟩ h
            refine Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
              (Prod.ext (funext fun a => ?_) (funext fun a => ?_)))
            · have hg := congrFun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
                ⟨a.1, lt_trans a.2 j.2⟩
              simpa [decompV, a.2] using hg
            · have hb := congrFun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
                ⟨a.1, lt_trans a.2 j.2⟩
              simpa [decompV, a.2] using hb
          have hinv : ∀ v ∈ (νu.map V).support, decompV (compV v) = v := by
            intro v hv
            rw [PMF.support_map] at hv; obtain ⟨ω, hω, rfl⟩ := hv
            have hU : U ω = (j, r, sp) := by
              have := (PMF.mem_support_iff _ _).mp hω
              dsimp only [νu] at this
              rw [conditionalSnd_map_prodMk_apply ν U hu] at this
              by_contra hne; simp [hne] at this
            have hj : ω.2.2.2.1 = j := (Prod.mk.inj hU).1
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
              (funext a; dsimp only [decompV, compV, V]; rw [hj]; split_ifs <;> simp)
          have hmap_back : ((νu.map V).map compV).map decompV = νu.map V := by
            rw [PMF.map_comp]
            ext v; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single v]
            · by_cases hv : v ∈ (νu.map V).support
              · simp [hinv v hv]
              · have h0 : (νu.map V) v = 0 := ((νu.map V).apply_eq_zero_iff v).mpr hv
                simp [h0]
            · intro v' _ hne
              by_cases hv' : v' ∈ (νu.map V).support
              · simp [hinv v' hv', hne.symm]
              · have h0 : (νu.map V) v' = 0 := ((νu.map V).apply_eq_zero_iff v').mpr hv'
                simp [h0]
            · intro h; exact absurd (Finset.mem_univ v) h
          conv_lhs => rw [← hmap_back]
          exact entropy_map_of_injective _ hdecomp_inj
        have hlog_card := entropy_le_log_card ((νu.map V).map compV)
        have hcard_eq :
            (Fintype.card (Fin (2 ^ C) × Bool × (Fin j.1 → Bool) × (Fin j.1 → Bool)) : ℝ) =
            (2 : ℝ) ^ (C + 1 + j.1 + j.1) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_pi,
            Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [pow_add, pow_add, pow_add, pow_one]; ring
        rw [hcard_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_card
        have hj_le : (j.1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast j.2.le
        have hcast : ((C + 1 + j.1 + j.1 : ℕ) : ℝ) = (C : ℝ) + 1 + (j.1 : ℝ) + (j.1 : ℝ) := by
          push_cast; ring
        linarith
      have hRem_inv_nn : (0 : ℝ) ≤ (Rem.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have h34_pos : (0 : ℝ) < (3 / 4 : ℝ) * (Q₁.card : ℝ) := mul_pos (by norm_num) hQ₁_pos
      have hC_nn : (0 : ℝ) ≤ (C : ℝ) + 2 * (l : ℝ) + 1 := by
        have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        linarith
      calc (Rem.card : ℝ)⁻¹ * ∑ q ∈ Rem, mutualInfo (νu.map fun ω => (ω.1 q, V ω))
          ≤ (Rem.card : ℝ)⁻¹ * ((C : ℝ) + 2 * (l : ℝ) + 1) := by
            rw [hsum_eq]
            exact mul_le_mul_of_nonneg_left (hds.trans hmi_le_ent) hRem_inv_nn
        _ ≤ ((3 / 4 : ℝ) * (Q₁.card : ℝ))⁻¹ * (3 * ((C : ℝ) + (l : ℝ))) := by
            have h1 : (Rem.card : ℝ)⁻¹ ≤ ((3 / 4 : ℝ) * (Q₁.card : ℝ))⁻¹ :=
              inv_anti₀ h34_pos hRem_ge
            have h2 : (C : ℝ) + 2 * (l : ℝ) + 1 ≤ 3 * ((C : ℝ) + (l : ℝ)) := by
              have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
              linarith
            exact mul_le_mul h1 h2 hC_nn (inv_nonneg.mpr h34_pos.le)
        _ = 4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) := by
            rw [mul_inv, div_eq_mul_inv]; ring
    calc _ ≤ ∑ u, ((ν.map U) u).toReal * (4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) :=
          Finset.sum_le_sum fun u _ => hperU u
      _ = 4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
  -- Step 5: Divide by `Pr[E₂] ≥ 9 / 10`.
  have hcomb : (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal *
        (∑ zq, ((νE.map Zq) zq).toReal *
          klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS) ≤
      4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) :=
    hkl_le_mi.trans (hmi_eq_cond ▸ hmi_ub)
  have hsum_nn : 0 ≤ ∑ zq, ((νE.map Zq) zq).toReal *
      klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS := by
    refine Finset.sum_nonneg fun zq _ => ?_
    by_cases hz : (νE.map Zq) zq = 0
    · simp [hz]
    refine mul_nonneg ENNReal.toReal_nonneg (klDivBits_nonneg ?_)
    intro s hs
    have hsup := support_conditionalSnd_subset_map_snd
      (νE.map fun ω => (Zq ω, sVal ω)) (by
        have : (νE.map fun ω => (Zq ω, sVal ω)).map Prod.fst = νE.map Zq := by
          rw [PMF.map_comp]; rfl
        rwa [this]) hs
    have hsub : (νE.map sVal).support ⊆ μS.support := by
      intro x hx
      rw [← combBasePMF_map_sVal hlQ hl1 μS μT hη0 hη1]
      rw [PMF.support_map] at hx ⊢
      obtain ⟨ω, hω, rfl⟩ := hx
      exact ⟨ω, ((PMF.mem_support_filter_iff hE₂_supp).mp hω).2, rfl⟩
    have hsndE : (νE.map fun ω => (Zq ω, sVal ω)).map Prod.snd = νE.map sVal := by
      rw [PMF.map_comp]; rfl
    exact hsub (hsndE ▸ hsup)
  have h910 : (9 / 10 : ℝ) * (∑ zq, ((νE.map Zq) zq).toReal *
        klDivBits (conditionalSnd (νE.map fun ω => (Zq ω, sVal ω)) zq) μS) ≤
      4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hprobE₂_ge hsum_nn).trans hcomb
  have h409 : (4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) / (9 / 10 : ℝ) ≤
      5 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) := by
    have hnn : 0 ≤ ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg l)) (Nat.cast_nonneg _)
    calc (4 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) / (9 / 10 : ℝ)
        = (40 / 9 : ℝ) * (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) := by ring
      _ ≤ 5 * (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = 5 * ((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) := by ring
  linarith

/-- **Counterexample to the literal denominator `m` in `cl:little_info_s` (`main.tex:756`)**:
when `|Q₁| = k` and `m = 20 k` (`g_i = 1 / 10`), `α = Bool`, `μS = Unif(Bool)`, `C = k`, `l = 1`,
`E₂ = univ`, and `M(sVec, _) = sVec|_{Q₁}`, `M` determines `S_{ρ_J}` with certainty so
`E[D_KL(S_{ρ_J}|_{Z,ρ_J,E₂} ‖ μS)] = 1`, whereas `5 (C + l) / m = 5 (k + 1) / (20 k) < 1`
for every `k ≥ 2`. -/
theorem cl_little_info_s_literal_m_counterexample (k : ℕ) (hk : 2 ≤ k) :
    let m := 20 * k
    let Q₁ : Finset (Fin m) := Finset.univ.filter fun q : Fin m => q.1 < k
    let C := k
    let l := 1
    let μS : PMF Bool := PMF.uniformOfFintype Bool
    let μT : PMF Unit := PMF.pure ()
    let M : (Fin m → Bool) → Unit → Fin (2 ^ C) := fun sVec _ =>
      (Fintype.equivFinOfCardEq (by simp [C, Fintype.card_pi, Fintype.card_bool] :
        Fintype.card (Fin k → Bool) = 2 ^ C)) (fun j : Fin k => sVec ⟨j.1, by omega⟩)
    have hQ₁_card : Q₁.card = k := by
      conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
      refine Finset.card_bij
        (fun (q : Fin m) (hq : q ∈ Q₁) => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin k)) ?_ ?_ ?_
      · intro q _; exact Finset.mem_univ _
      · intro q₁ _ q₂ _ h; exact Fin.ext (congrArg (Fin.val (n := k)) h)
      · intro j _
        exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    let ν := combBasePMF (Q₁ := Q₁) (by omega : l ≤ Q₁.card) le_rfl μS μT
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    let Zq : CombOmega m Q₁ l Bool Unit → ZTuple m l C Bool × Fin m :=
      fun ω => (zVal μT (fun _ _ _ => 0) M (fun _ => Q₁) ω, qVal ω)
    5 * ((C : ℝ) + (l : ℝ)) / (m : ℝ) <
      ∑ zq, ((ν.map Zq) zq).toReal *
        klDivBits (conditionalSnd (ν.map fun ω => (Zq ω, sVal ω)) zq) μS := by
  classical
  intro m Q₁ C l μS μT M hQ₁_card ν Zq
  let eBits : (Fin k → Bool) ≃ Fin (2 ^ C) :=
    Fintype.equivFinOfCardEq (by simp [C, Fintype.card_pi, Fintype.card_bool])
  have hdet (zq : ZTuple m l C Bool × Fin m) (hz : (ν.map Zq) zq ≠ 0) :
      ∃ b₀ : Bool, conditionalSnd (ν.map fun ω => (Zq ω, sVal ω)) zq = PMF.pure b₀ := by
    have hsupp : zq ∈ (ν.map Zq).support := hz
    rw [PMF.support_map] at hsupp
    obtain ⟨ω₀, -, rfl⟩ := hsupp
    refine ⟨sVal ω₀, ?_⟩
    have hq_lt : (qVal ω₀).1 < k := (Finset.mem_filter.mp (ω₀.2.2.1.2.2 ω₀.2.2.2.1)).2
    have hagree (ω : CombOmega m Q₁ l Bool Unit) (hZ : Zq ω = Zq ω₀) : sVal ω = sVal ω₀ := by
      have hm : M ω.1 ω.2.1 = M ω₀.1 ω₀.2.1 := (Prod.mk.inj (Prod.mk.inj hZ).1).1
      have hq : qVal ω = qVal ω₀ := (Prod.mk.inj hZ).2
      have hvec : (fun j : Fin k => ω.1 ⟨j.1, by omega⟩) =
          (fun j : Fin k => ω₀.1 ⟨j.1, by omega⟩) := eBits.injective hm
      have hbit := congrFun hvec ⟨(qVal ω₀).1, hq_lt⟩
      rw [sVal_apply, hq]
      exact hbit
    ext b
    have hfst : (ν.map fun ω => (Zq ω, sVal ω)).map Prod.fst = ν.map Zq := by
      rw [PMF.map_comp]; rfl
    rw [conditionalSnd_apply _ _ (by rwa [hfst]), hfst]
    by_cases hb : b = sVal ω₀
    · subst hb
      rw [PMF.pure_apply_self]
      have hnum : (ν.map fun ω => (Zq ω, sVal ω)) (Zq ω₀, sVal ω₀) = (ν.map Zq) (Zq ω₀) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω => ?_
        by_cases hZ : Zq ω₀ = Zq ω
        · have hs := hagree ω hZ.symm
          simp [hZ, hs]
        · have hne : (Zq ω₀, sVal ω₀) ≠ (Zq ω, sVal ω) := fun h => hZ (Prod.mk.inj h).1
          simp [hZ, hne]
      rw [hnum, ENNReal.div_self hz (PMF.apply_ne_top _ _)]
    · rw [PMF.pure_apply_of_ne _ _ hb]
      have hnum : (ν.map fun ω => (Zq ω, sVal ω)) (Zq ω₀, b) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hne : (Zq ω₀, b) ≠ (Zq ω, sVal ω) := fun h =>
          hb ((Prod.mk.inj h).2.trans (hagree ω (Prod.mk.inj h).1.symm))
        simp [hne]
      rw [hnum, ENNReal.zero_div]
  have hkl_one (b₀ : Bool) : klDivBits (PMF.pure b₀) μS = 1 := by
    rw [klDivBits_eq_sum, Finset.sum_eq_single b₀]
    · simp [μS, PMF.uniformOfFintype_apply]
    · intro b _ hne; simp [PMF.pure_apply_of_ne _ _ hne]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have hsum_eq : ∑ zq, ((ν.map Zq) zq).toReal *
        klDivBits (conditionalSnd (ν.map fun ω => (Zq ω, sVal ω)) zq) μS = 1 := by
    calc ∑ zq, ((ν.map Zq) zq).toReal *
            klDivBits (conditionalSnd (ν.map fun ω => (Zq ω, sVal ω)) zq) μS
        = ∑ zq, ((ν.map Zq) zq).toReal := by
          refine Finset.sum_congr rfl fun zq _ => ?_
          by_cases hz : (ν.map Zq) zq = 0
          · simp [hz]
          · obtain ⟨b₀, hb₀⟩ := hdet zq hz
            rw [hb₀, hkl_one b₀, mul_one]
      _ = 1 := sum_toReal (ν.map Zq)
  rw [hsum_eq]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  dsimp only [C, l, m]
  push_cast
  rw [div_lt_one (by linarith)]
  linarith

end Papers.arxiv_2510_17717
