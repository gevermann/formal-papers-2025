module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.GammaLiminf

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort

/-!
# Recovery Sequence Construction for the Continuum `Γ`-Limit

This module formalizes the recovery sequence construction (upper bound) of Theorem 3.8 in
Braides and Caragiulo (`arXiv:2503.16230v1`), constructing for every twisted step profile
`r : TwistedStepProfile (2 * h*) j` and sequence `N m → ∞` with `(N m : ZMod (2 * h*)) = j` a
sequence of periodic spin configurations `σ m` converging to `r` in Definition 3.2 (and hence in
`L^1((0, 1])` and `L^q((0, 1])` for `1 ≤ q`) with `limsup F_{N m}(σ m) ≤ F^j_∞(r)`.

## Main declarations

* `gamma_recovery_spinSeq`: Theorem 3.8 recovery sequence construction in Definition 3.2, `L^1`,
  and `L^q` (`1 ≤ q`) topologies.
* `renormalizedProfileEnergy_exists_recovery`: recovery-sequence property for the lifted discrete
  functional `renormalizedProfileEnergy`.

## Source correspondence

* Compiled lines 676–697 of `BraCar.tex` (`arXiv:2503.16230v1`):
  Theorem 3.8 upper-bound / recovery construction.

## Formalization Notes

* Uses twisted `1`-periodicity `r(x + 1) = r(x) + j` in `TwistedStepProfile (2 * h*) j` (Erratum
  #3) so that the jump-sum compatibility condition holds on every segment.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter MeasureTheory Set
open scoped Topology

private theorem zmod_dvd_sub_nat {m A B : ℕ} [NeZero m] (hAB : A ≤ B)
    (hmod : (A : ZMod m) = (B : ZMod m)) : m ∣ (B - A) := by
  have hdvd : (m : ℤ) ∣ ((B : ℤ) - (A : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub A B m).mp (by simpa using hmod)
  obtain ⟨q, hq⟩ := hdvd
  have hq_nn : 0 ≤ q := by
    have h1 : (0 : ℤ) ≤ (B : ℤ) - (A : ℤ) := by omega
    have h2 : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    nlinarith
  lift q to ℕ using hq_nn
  exact ⟨q, by omega⟩

private theorem segmentOffset_eq_range_sum (hStar : ℕ) :
    ∀ (ds : List (List ℕ)) (cs : List ℕ) (k : ℕ), ds.length = cs.length → k ≤ ds.length →
      segmentOffset hStar ds cs k =
        ∑ i ∈ Finset.range k, ((ds[i]?.elim [] id).sum + (cs[i]?.elim 0 id) * hStar)
  | [], [], 0, _, _ => by simp
  | [], [], _ + 1, _, hk => by simp at hk
  | _ :: _, _ :: _, 0, _, _ => by simp
  | D :: ds, M :: cs, k + 1, hlen, hk => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [List.length_cons, Nat.succ_le_succ_iff] at hk
    rw [segmentOffset_succ, segmentOffset_eq_range_sum hStar ds cs k hlen hk,
      Finset.sum_range_succ']
    simp [Nat.add_assoc, Nat.add_comm]
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen

private theorem gamma_recovery_jumpPoints_empty {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (r : TwistedStepProfile (2 * hStar) j) (hempty : r.jumpPoints = ∅) :
    ∃ σ : ∀ m, ZMod (N m) → Bool,
      ConvergesToPhaseProfile hN_mod σ r ∧
      limsup (fun m ↦ (renormalizedEnergy (N m) p J hStar (σ m) : EReal)) atTop ≤
        limitFunctional p J hStar j r := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have hj0 : j = 0 := by
    rw [← twisted_jump_sum_eq r, hempty, Finset.sum_empty]
  subst hj0
  let v₀ : ZMod (2 * hStar) := r.toFun 1
  have hr_const : ∀ x ∈ Set.Ioc (0 : ℝ) 1, r.toFun x = v₀ := fun x hx ↦ by
    have hdisj : ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ∉ r.jumpPoints := fun y _ hy ↦ by
      rw [hempty] at hy; simp at hy
    exact r.eq_on_Ioc_of_disjoint_jumpPoints le_rfl zero_lt_one le_rfl hdisj x hx
  have hr_eq_single : r = TwistedStepProfile.ofSingle (2 * hStar) 0 v₀ := by
    refine TwistedStepProfile.ext fun x ↦ ?_
    rw [r.toFun_eq_periodicWrap x,
      (TwistedStepProfile.ofSingle (2 * hStar) 0 v₀).toFun_eq_periodicWrap x]
    simp only [mul_zero, add_zero, hr_const _ (periodicWrap_mem_Ioc x),
      TwistedStepProfile.ofSingle_apply_Ioc _ _ (periodicWrap_mem_Ioc x)]
  have hF_zero : limitFunctional p J hStar 0 r = 0 := by
    rw [hr_eq_single, limitFunctional_ofSingle hp hregime hmin,
      antiPhaseDensity_zero hp hregime hmin, EReal.coe_zero]
  have hdvd : ∀ m, 2 * hStar ∣ N m := fun m ↦
    (ZMod.natCast_eq_zero_iff (N m) (2 * hStar)).mp (hN_mod m)
  let σ : ∀ m, ZMod (N m) → Bool := fun m i ↦
    let K := N m / (2 * hStar)
    let τ : ZMod (N m) := (v₀.val : ZMod (N m))
    stateOfBlocks (List.replicate (2 * K) hStar) (ZMod.cast (i - τ))
  have hprof_eq : ∀ m, (phaseProfile hStar (σ m)).castTwist (hN_mod m) = r := fun m ↦ by
    have hN_pos : 0 < N m := Nat.pos_of_ne_zero (NeZero.ne (N m))
    obtain ⟨K, hNK⟩ := hdvd m
    have hK_eq : N m / (2 * hStar) = K := by rw [hNK, Nat.mul_div_cancel_left _ (by omega)]
    have hK_pos : 0 < K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, mul_zero] at hNK; omega
    have h2h_le : 2 * hStar ≤ N m := by rw [hNK]; exact Nat.le_mul_of_pos_right _ hK_pos
    have hN_eq : N m = 2 * K * hStar := by rw [hNK]; ring
    have hsum : (modulatedBlocks hStar [[]] [2 * K]).sum = N m := by
      rw [modulatedBlocks_singleton, List.nil_append, List.sum_replicate, smul_eq_mul, hN_eq]
    let τ : ZMod (N m) := (v₀.val : ZMod (N m))
    have hτ_val : τ.val = v₀.val :=
      ZMod.val_natCast_of_lt ((ZMod.val_lt v₀).trans_le h2h_le)
    have hrep : ∀ i : ZMod (N m),
        σ m (i + τ) = stateOfBlocks (modulatedBlocks hStar [[]] [2 * K]) (ZMod.cast i) := by
      intro i
      dsimp only [σ]
      rw [hK_eq, add_sub_cancel_right, modulatedBlocks_singleton, List.nil_append]
    refine TwistedStepProfile.ext fun x ↦ ?_
    rw [TwistedStepProfile.castTwist_toFun_apply,
      ((phaseProfile hStar (σ m)).toFun_eq_periodicWrap x), r.toFun_eq_periodicWrap x,
      mul_zero, add_zero, hr_const _ (periodicWrap_mem_Ioc x)]
    have hsub : ((Int.ceil x - 1 : ℤ) : ZMod (2 * hStar)) * (N m : ZMod (2 * hStar)) = 0 := by
      rw [hN_mod m, mul_zero]
    rw [hsub, add_zero]
    let y := periodicWrap x
    have hy : y ∈ Set.Ioc (0 : ℝ) 1 := periodicWrap_mem_Ioc x
    have hN_r : (0 : ℝ) < N m := Nat.cast_pos.mpr hN_pos
    have hv_lt : (v₀.val : ℝ) < N m := by exact_mod_cast (ZMod.val_lt v₀).trans_le h2h_le
    by_cases hy_gt : (τ.val : ℝ) / (N m : ℝ) < y
    · have hy_seg : y ∈ Set.Ioc
          ((((τ.val : ℤ) + (segmentOffset hStar [[]] [2 * K] 0 : ℤ) +
            (([[]] : List (List ℕ))[0].sum : ℤ) : ℤ) : ℝ) / (N m : ℝ))
          ((((τ.val : ℤ) + (segmentOffset hStar [[]] [2 * K] 0 : ℤ) +
            (([[]] : List (List ℕ))[0].sum : ℤ) +
            ((([2 * K] : List ℕ)[0] * hStar : ℕ) : ℤ) : ℤ) : ℝ) / (N m : ℝ)) := by
        simp only [segmentOffset_zero, List.getElem_cons_zero, List.sum_nil, Nat.cast_zero,
          add_zero, Int.cast_natCast]
        refine ⟨hy_gt, hy.2.trans ?_⟩
        rw [le_div_iff₀ hN_r, one_mul]
        have hN_cast : (N m : ℝ) = ((2 * K * hStar : ℕ) : ℝ) := by exact_mod_cast hN_eq
        have hle_n : (2 * K * hStar : ℝ) ≤ (τ.val : ℝ) + (2 * K * hStar : ℝ) :=
          le_add_of_nonneg_left (Nat.cast_nonneg _)
        rw [hN_cast]; exact_mod_cast (Nat.le_add_left (2 * K * hStar) τ.val)
      have hev := phaseProfile_eq_on_modulatedBlocks_segment (hStar := hStar) rfl
        (fun D hD ↦ by
          obtain rfl := List.mem_singleton.mp hD
          exact ⟨Even.zero, fun _ hb ↦ by cases hb⟩)
        (fun M hM ↦ by
          obtain rfl := List.mem_singleton.mp hM
          exact ⟨⟨K, by ring⟩, by omega⟩)
        hsum hrep (idx := 0) (by simp) hy_seg
      simp only [segmentOffset_zero, List.getElem_cons_zero, List.sum_nil, Nat.cast_zero,
        add_zero, Int.cast_natCast, hτ_val, ZMod.natCast_zmod_val] at hev
      change (phaseProfile hStar (σ m)).toFun y = v₀
      exact hev
    · have hy_seg : y + 1 ∈ Set.Ioc
          ((((τ.val : ℤ) + (segmentOffset hStar [[]] [2 * K] 0 : ℤ) +
            (([[]] : List (List ℕ))[0].sum : ℤ) : ℤ) : ℝ) / (N m : ℝ))
          ((((τ.val : ℤ) + (segmentOffset hStar [[]] [2 * K] 0 : ℤ) +
            (([[]] : List (List ℕ))[0].sum : ℤ) +
            ((([2 * K] : List ℕ)[0] * hStar : ℕ) : ℤ) : ℤ) : ℝ) / (N m : ℝ)) := by
        simp only [segmentOffset_zero, List.getElem_cons_zero, List.sum_nil, Nat.cast_zero,
          add_zero, Int.cast_natCast]
        have hy_le : y ≤ (τ.val : ℝ) / (N m : ℝ) := le_of_not_gt hy_gt
        refine ⟨?_, ?_⟩
        · have h1 : (τ.val : ℝ) / (N m : ℝ) < 1 := by
            rw [div_lt_one hN_r, hτ_val]; exact hv_lt
          linarith [hy.1]
        · rw [le_div_iff₀ hN_r]
          have h1 : (y + 1) * (N m : ℝ) ≤ (τ.val : ℝ) + (N m : ℝ) := by
            have := (le_div_iff₀ hN_r).mp hy_le
            linarith
          have hN_cast : (N m : ℝ) = ((2 * K * hStar : ℕ) : ℝ) := by exact_mod_cast hN_eq
          push_cast at hN_cast ⊢; linarith
      have hev := phaseProfile_eq_on_modulatedBlocks_segment (hStar := hStar) rfl
        (fun D hD ↦ by
          obtain rfl := List.mem_singleton.mp hD
          exact ⟨Even.zero, fun _ hb ↦ by cases hb⟩)
        (fun M hM ↦ by
          obtain rfl := List.mem_singleton.mp hM
          exact ⟨⟨K, by ring⟩, by omega⟩)
        hsum hrep (idx := 0) (by simp) hy_seg
      simp only [segmentOffset_zero, List.getElem_cons_zero, List.sum_nil, Nat.cast_zero,
        add_zero, Int.cast_natCast, hτ_val, ZMod.natCast_zmod_val] at hev
      have htw := ((phaseProfile hStar (σ m)).castTwist (hN_mod m)).twist_add_one y
      rw [add_zero, TwistedStepProfile.castTwist_toFun_apply,
        TwistedStepProfile.castTwist_toFun_apply] at htw
      change (phaseProfile hStar (σ m)).toFun y = v₀
      exact htw.symm.trans hev
  refine ⟨σ, ?_, ?_⟩
  · rw [convergesToPhaseProfile_def]
    refine ⟨[1], by simp, by simp,
      fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨zero_lt_one, le_rfl⟩,
      fun k a b _ _ _ ↦ Eventually.of_forall fun m x _ ↦ by rw [hprof_eq m]⟩
  · have hE0 : ∀ m, renormalizedEnergy (N m) p J hStar (σ m) = 0 := fun m ↦ by
      obtain ⟨K, hNK⟩ := hdvd m
      have hK_eq : N m / (2 * hStar) = K := by rw [hNK, Nat.mul_div_cancel_left _ (by omega)]
      have hN_pos : 0 < N m := Nat.pos_of_ne_zero (NeZero.ne (N m))
      have hK_pos : 0 < K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0, mul_zero] at hNK; omega
      have hN_eq : N m = 2 * K * hStar := by rw [hNK]; ring
      let τ : ZMod (N m) := (v₀.val : ZMod (N m))
      have hfun : (fun i : ZMod (N m) ↦ σ m (i + τ)) =
          fun i ↦ stateOfBlocks (List.replicate (2 * K) hStar) (ZMod.cast i) := by
        ext i; dsimp only [σ]; rw [hK_eq, add_sub_cancel_right]
      have hsum_rep : (List.replicate (2 * K) hStar).sum = N m := by
        rw [List.sum_replicate, smul_eq_mul, hN_eq]
      have hE_eq : energy (N m) p J (σ m) = (N m : ℝ) * periodicEnergyPerSite p J hStar := by
        rw [← energy_translate (N m) p J (σ m) τ, hfun, energy_cast_eq hsum_rep.symm,
          energy_periodic_blocks_eq hhStar ⟨K, by ring⟩ (by omega) hp J, hsum_rep]
      rw [renormalizedEnergy_apply, hE_eq, sub_self]
    simp_rw [hE0, EReal.coe_zero, Filter.limsup_const, hF_zero, le_rfl]

private noncomputable def cutSeq (N : ℕ → ℕ) (hN_top : Tendsto N atTop atTop)
    (N_thresh : ℕ → ℕ) : ℕ → ℕ
  | 0 => Classical.choose (tendsto_atTop_atTop.mp hN_top (N_thresh 0))
  | n + 1 => max (cutSeq N hN_top N_thresh n + 1)
      (Classical.choose (tendsto_atTop_atTop.mp hN_top (N_thresh (n + 1))))

private theorem cutSeq_strictMono (N : ℕ → ℕ) (hN_top : Tendsto N atTop atTop)
    (N_thresh : ℕ → ℕ) : StrictMono (cutSeq N hN_top N_thresh) :=
  strictMono_nat_of_lt_succ fun _ ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private theorem cutSeq_spec (N : ℕ → ℕ) (hN_top : Tendsto N atTop atTop)
    (N_thresh : ℕ → ℕ) :
    ∀ n m, cutSeq N hN_top N_thresh n ≤ m → N_thresh n ≤ N m := fun n ↦ by
  induction n with
  | zero =>
    intro m hm
    exact Classical.choose_spec (tendsto_atTop_atTop.mp hN_top (N_thresh 0)) m hm
  | succ n _ =>
    intro m hm
    exact Classical.choose_spec (tendsto_atTop_atTop.mp hN_top (N_thresh (n + 1))) m
      ((le_max_right _ _).trans hm)

private theorem gamma_recovery_stage {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} (r : TwistedStepProfile (2 * hStar) j)
    {S : ℕ} (hS : 0 < S) (xPt : Fin S → ℝ) (hxPt_Ioc : ∀ idx : Fin S, xPt idx ∈ Set.Ioc (0 : ℝ) 1)
    (j_seg : Fin S → ZMod (2 * hStar)) (hj_sum : (∑ idx : Fin S, j_seg idx) = j)
    (hphi_sum_eq : (∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx)) =
      ∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x))
    (hseg_val : ∀ idx : Fin S,
      r.toFun (xPt ⟨0, hS⟩) + (∑ a : Fin S, if a ≤ idx then j_seg a else 0) =
        r.rightLim (xPt idx))
    (gPt : ℕ → ℝ) (gap : Fin S → ℝ)
    (hgap_pos : ∀ idx : Fin S, 0 < gap idx) (hgap_sum : (∑ idx : Fin S, gap idx) = 1)
    (hgap_le1 : ∀ idx : Fin S, gap idx ≤ 1)
    (hgap_partial : ∀ idx : Fin S,
      xPt ⟨0, hS⟩ + (∑ a ∈ Finset.univ.filter (· < idx), gap a) = xPt idx)
    (hg_eq_fn : ∀ idx : Fin S, gPt (idx.val + 1) = xPt idx + gap idx)
    (g_min : ℝ) (hg_min_pos : 0 < g_min) (hg_min_le : ∀ idx : Fin S, g_min ≤ gap idx) :
    ∀ n : ℕ, ∃ N_thresh : ℕ, 4 * hStar + 1 ≤ N_thresh ∧
      ∀ (M : ℕ) [NeZero M], N_thresh ≤ M → (M : ZMod (2 * hStar)) = j →
        ∃ σ_M : ZMod M → Bool,
          renormalizedEnergy M p J hStar σ_M ≤
            (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) +
              1 / ((n : ℝ) + 1) ∧
          ∃ (defs : List (List ℕ)) (cnts : List ℕ) (τ : ZMod M)
              (hd : defs.length = S) (hc : cnts.length = S),
            (∀ D ∈ defs, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
            (∀ K ∈ cnts, Even K ∧ 2 ≤ K) ∧
            (modulatedBlocks hStar defs cnts).sum = M ∧
            (∀ i : ZMod M, σ_M (i + τ) =
              stateOfBlocks (modulatedBlocks hStar defs cnts) (ZMod.cast i)) ∧
            (∀ idx : Fin S,
              |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
                (((defs[idx.val]'(by rw [hd]; exact idx.isLt)).sum : ℤ) : ℤ) : ℤ) : ℝ) /
                  (M : ℝ) - xPt idx| < 1 / ((n : ℝ) + 1) ∧
              |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
                ((defs[idx.val]'(by rw [hd]; exact idx.isLt)).sum : ℤ) +
                (((cnts[idx.val]'(by rw [hc]; exact idx.isLt) * hStar : ℕ) : ℤ)) : ℤ) : ℝ) /
                  (M : ℝ) - gPt (idx.val + 1)| < 1 / ((n : ℝ) + 1) ∧
              (((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
                ((defs[idx.val]'(by rw [hd]; exact idx.isLt)).sum : ℤ) : ℤ) :
                  ZMod (2 * hStar)) =
                r.rightLim (xPt idx)) := by
  classical
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  intro n
  let ε_seg : ℝ := 1 / (2 * (S : ℝ) * ((n : ℝ) + 1))
  have hε_seg : 0 < ε_seg := by positivity
  have hex_D : ∀ idx : Fin S, ∃ (D : List ℕ) (M0 : ℕ),
      Even M0 ∧ 2 ≤ M0 ∧ Even D.length ∧ (∀ b ∈ D, 0 < b) ∧
      (D.sum : ZMod (2 * hStar)) = j_seg idx ∧
      ∀ K : ℕ, Even K → M0 ≤ K →
        renormalizedEnergy (singleDefectBlocks hStar D K).sum p J hStar
          (stateOfBlocks (singleDefectBlocks hStar D K)) ≤
          antiPhaseDensity p J hStar (j_seg idx) + ε_seg := fun idx ↦
    exists_defect_renormalizedEnergy_le hp hJ hregime huniq (j_seg idx) hε_seg
  choose D_n M0_fin _ _ hDn_ev hDn_pos hDn_mod hDn_en using hex_D
  let M0_n : ℕ := 2 * (1 + Finset.univ.sup' Finset.univ_nonempty M0_fin)
  have hM0_n_ge : ∀ idx : Fin S, M0_fin idx ≤ M0_n := fun idx ↦ by
    have := Finset.le_sup' M0_fin (Finset.mem_univ idx)
    omega
  let defs : List (List ℕ) := List.ofFn D_n
  let D_tot : ℕ := (defs.map List.sum).sum
  obtain ⟨C_n, hC_pos, hdec_n⟩ := iterated_decoupling_renormalized hp J hhStar D_tot
  let B_err : ℝ := (4 * (hStar : ℝ) + 1) + (D_tot : ℝ) +
    ((S : ℝ) + 1) * (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ))
  have hB_nonneg : 0 ≤ B_err := by positivity
  let α_err : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hα_err_pos : 0 < α_err := by positivity
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨K_dec, hK_dec⟩ := (Metric.tendsto_atTop.mp (by
    have ht := (tendsto_rpow_neg_atTop hp1).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub] using ht.const_mul (C_n * (S : ℝ)))) α_err hα_err_pos
  obtain ⟨Q_pos, hQ_pos⟩ := exists_nat_gt ((M0_n : ℝ) / (2 * g_min) + (K_dec : ℝ) / (2 * g_min) +
    2 / g_min + 2)
  obtain ⟨N_pos_b, hN_pos_b⟩ := exists_nat_gt (B_err * ((n : ℝ) + 1))
  let N_thresh : ℕ := max (4 * hStar + 1) (max (D_tot + 2 * hStar * (Q_pos + 1)) N_pos_b)
  refine ⟨N_thresh, le_max_left _ _, fun M hM_ne hM_ge hM_mod ↦ ?_⟩
  have hD_tot_eq : D_tot = ∑ idx : Fin S, (D_n idx).sum := by
    dsimp only [D_tot, defs]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  have hD_le_M : D_tot ≤ M := by
    have : D_tot ≤ N_thresh :=
      (le_add_right le_rfl).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact this.trans hM_ge
  have hD_mod_M : (D_tot : ZMod (2 * hStar)) = (M : ZMod (2 * hStar)) := by
    rw [hD_tot_eq, hM_mod, ← hj_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ hDn_mod idx
  have hdvd_M : 2 * hStar ∣ (M - D_tot) := zmod_dvd_sub_nat hD_le_M hD_mod_M
  let Q_tot : ℕ := (M - D_tot) / (2 * hStar)
  have hQ_tot_eq : Q_tot * (2 * hStar) + D_tot = M := by
    have hmul : (M - D_tot) / (2 * hStar) * (2 * hStar) = M - D_tot :=
      Nat.div_mul_cancel hdvd_M
    dsimp only [Q_tot]; omega
  have hQ_gt : Q_pos < Q_tot := by
    have h1 : D_tot + 2 * hStar * (Q_pos + 1) ≤ M :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM_ge
    nlinarith
  have hQ_real : (M0_n : ℝ) / (2 * g_min) + (K_dec : ℝ) / (2 * g_min) + 2 / g_min + 2 <
      (Q_tot : ℝ) := hQ_pos.trans (by exact_mod_cast hQ_gt)
  let lastIdx : Fin S := ⟨S - 1, Nat.sub_lt hS Nat.one_pos⟩
  have hlast_lt : ¬ (lastIdx.val + 1 < S) := by dsimp only [lastIdx]; omega
  let k_fn : Fin S → ℕ := fun idx ↦
    if idx.val + 1 < S then Nat.floor (gap idx * (Q_tot : ℝ))
    else Q_tot - ∑ a ∈ Finset.univ.erase lastIdx, Nat.floor (gap a * (Q_tot : ℝ))
  have hsum_erase_le :
      (∑ a ∈ Finset.univ.erase lastIdx, Nat.floor (gap a * (Q_tot : ℝ))) ≤ Q_tot := by
    have hr : ((∑ a ∈ Finset.univ.erase lastIdx,
        Nat.floor (gap a * (Q_tot : ℝ)) : ℕ) : ℝ) ≤ (Q_tot : ℝ) := by
      push_cast
      calc (∑ a ∈ Finset.univ.erase lastIdx, (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ))
          ≤ ∑ a ∈ Finset.univ.erase lastIdx, gap a * (Q_tot : ℝ) :=
              Finset.sum_le_sum fun a _ ↦
                Nat.floor_le (mul_nonneg (hgap_pos a).le (Nat.cast_nonneg _))
        _ = (∑ a ∈ Finset.univ.erase lastIdx, gap a) * (Q_tot : ℝ) := by rw [Finset.sum_mul]
        _ ≤ 1 * (Q_tot : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            calc ∑ a ∈ Finset.univ.erase lastIdx, gap a
                ≤ ∑ a : Fin S, gap a :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    fun a _ _ ↦ (hgap_pos a).le
              _ = 1 := hgap_sum
        _ = (Q_tot : ℝ) := one_mul _
    exact Nat.cast_le.mp hr
  have hk_sum : (∑ idx : Fin S, k_fn idx) = Q_tot := by
    rw [← Finset.add_sum_erase Finset.univ k_fn (Finset.mem_univ lastIdx)]
    have heq_e : (∑ a ∈ Finset.univ.erase lastIdx, k_fn a) =
        ∑ a ∈ Finset.univ.erase lastIdx, Nat.floor (gap a * (Q_tot : ℝ)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hne_l : a ≠ lastIdx := (Finset.mem_erase.mp ha).1
      have hlt : a.val + 1 < S := by
        have : a.val ≠ S - 1 := fun hv ↦ hne_l (Fin.ext hv)
        omega
      simp [k_fn, hlt]
    have hlast_eq : k_fn lastIdx =
        Q_tot - ∑ a ∈ Finset.univ.erase lastIdx, Nat.floor (gap a * (Q_tot : ℝ)) := by
      simp only [k_fn, hlast_lt, ↓reduceIte]
    rw [heq_e, hlast_eq]
    omega
  have hk_lb : ∀ idx : Fin S, max M0_n K_dec ≤ 2 * k_fn idx ∧ 1 ≤ k_fn idx := fun idx ↦ by
    have hk_r : (M0_n : ℝ) / 2 + (K_dec : ℝ) / 2 + 1 < (k_fn idx : ℝ) := by
      by_cases hlt : idx.val + 1 < S
      · have hfl := Nat.lt_floor_add_one (gap idx * (Q_tot : ℝ))
        have hk_eq : (k_fn idx : ℝ) = (Nat.floor (gap idx * (Q_tot : ℝ)) : ℝ) := by
          simp [k_fn, hlt]
        have hgm : g_min * (Q_tot : ℝ) ≤ gap idx * (Q_tot : ℝ) :=
          mul_le_mul_of_nonneg_right (hg_min_le idx) (Nat.cast_nonneg _)
        have hgQ : (M0_n : ℝ) / 2 + (K_dec : ℝ) / 2 + 2 + 2 * g_min < g_min * (Q_tot : ℝ) := by
          have := mul_lt_mul_of_pos_left hQ_real hg_min_pos
          have hne_g : g_min ≠ 0 := hg_min_pos.ne'
          field_simp [hne_g] at this ⊢
          linarith
        linarith
      · have hidx_l : idx = lastIdx := by
          have h1 := idx.isLt
          exact Fin.ext (by dsimp only [lastIdx]; omega)
        subst hidx_l
        have hfl_sum : (∑ a ∈ Finset.univ.erase lastIdx, (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ)) ≤
            (1 - gap lastIdx) * (Q_tot : ℝ) := by
          calc ∑ a ∈ Finset.univ.erase lastIdx, (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ)
              ≤ ∑ a ∈ Finset.univ.erase lastIdx, gap a * (Q_tot : ℝ) :=
                Finset.sum_le_sum fun a _ ↦
                  Nat.floor_le (mul_nonneg (hgap_pos a).le (Nat.cast_nonneg _))
            _ = (∑ a ∈ Finset.univ.erase lastIdx, gap a) * (Q_tot : ℝ) := by rw [Finset.sum_mul]
            _ = (1 - gap lastIdx) * (Q_tot : ℝ) := by
                rw [← hgap_sum, ← Finset.add_sum_erase Finset.univ gap (Finset.mem_univ lastIdx)]
                ring
        have hlast_eq : (k_fn lastIdx : ℝ) = (Q_tot : ℝ) -
            ∑ a ∈ Finset.univ.erase lastIdx, (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ) := by
          have hkl : k_fn lastIdx =
              Q_tot - ∑ a ∈ Finset.univ.erase lastIdx, Nat.floor (gap a * (Q_tot : ℝ)) := by
            simp only [k_fn, hlast_lt, ↓reduceIte]
          rw [hkl, Nat.cast_sub hsum_erase_le, Nat.cast_sum]
        have hgm : g_min * (Q_tot : ℝ) ≤ gap lastIdx * (Q_tot : ℝ) :=
          mul_le_mul_of_nonneg_right (hg_min_le lastIdx) (Nat.cast_nonneg _)
        have hgQ : (M0_n : ℝ) / 2 + (K_dec : ℝ) / 2 + 2 < g_min * (Q_tot : ℝ) := by
          have := mul_lt_mul_of_pos_left hQ_real hg_min_pos
          have hne_g : g_min ≠ 0 := hg_min_pos.ne'
          field_simp [hne_g] at this ⊢
          linarith
        linarith
    have hM0_k : (M0_n : ℝ) ≤ 2 * (k_fn idx : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) M0_n, Nat.cast_nonneg (α := ℝ) K_dec]
    have hK_k : (K_dec : ℝ) ≤ 2 * (k_fn idx : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) M0_n, Nat.cast_nonneg (α := ℝ) K_dec]
    have h1_k : (0 : ℝ) < (k_fn idx : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) M0_n, Nat.cast_nonneg (α := ℝ) K_dec]
    exact ⟨max_le (by exact_mod_cast hM0_k) (by exact_mod_cast hK_k), Nat.cast_pos.mp h1_k⟩
  have hk_err : ∀ idx : Fin S, |(k_fn idx : ℝ) - gap idx * (Q_tot : ℝ)| ≤ (S : ℝ) := by
    intro idx
    by_cases hlt : idx.val + 1 < S
    · have hfl1 : (Nat.floor (gap idx * (Q_tot : ℝ)) : ℝ) ≤ gap idx * (Q_tot : ℝ) :=
        Nat.floor_le (mul_nonneg (hgap_pos idx).le (Nat.cast_nonneg _))
      have hfl2 := Nat.lt_floor_add_one (gap idx * (Q_tot : ℝ))
      have hk_eq : (k_fn idx : ℝ) = (Nat.floor (gap idx * (Q_tot : ℝ)) : ℝ) := by
        simp [k_fn, hlt]
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      rw [hk_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hidx_l : idx = lastIdx := by
        have h1 := idx.isLt
        exact Fin.ext (by dsimp only [lastIdx]; omega)
      subst hidx_l
      have hlast_eq : (k_fn lastIdx : ℝ) = (Q_tot : ℝ) -
          ∑ a ∈ Finset.univ.erase lastIdx, (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ) := by
        have hkl : k_fn lastIdx =
            Q_tot - ∑ a ∈ Finset.univ.erase lastIdx, Nat.floor (gap a * (Q_tot : ℝ)) := by
          simp only [k_fn, hlast_lt, ↓reduceIte]
        rw [hkl, Nat.cast_sub hsum_erase_le, Nat.cast_sum]
      have hgap_l : gap lastIdx * (Q_tot : ℝ) = (Q_tot : ℝ) -
          ∑ a ∈ Finset.univ.erase lastIdx, gap a * (Q_tot : ℝ) := by
        rw [← Finset.sum_mul]
        calc gap lastIdx * (Q_tot : ℝ)
            = (1 - ∑ a ∈ Finset.univ.erase lastIdx, gap a) * (Q_tot : ℝ) := by
                rw [← hgap_sum, ← Finset.add_sum_erase Finset.univ gap (Finset.mem_univ lastIdx)]
                ring_nf
          _ = (Q_tot : ℝ) - (∑ a ∈ Finset.univ.erase lastIdx, gap a) * (Q_tot : ℝ) := by ring
      have hdiff_eq : (k_fn lastIdx : ℝ) - gap lastIdx * (Q_tot : ℝ) =
          ∑ a ∈ Finset.univ.erase lastIdx,
            (gap a * (Q_tot : ℝ) - (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ)) := by
        rw [hlast_eq, hgap_l, Finset.sum_sub_distrib]; ring
      rw [hdiff_eq]
      have hnn : 0 ≤ ∑ a ∈ Finset.univ.erase lastIdx,
          (gap a * (Q_tot : ℝ) - (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ)) :=
        Finset.sum_nonneg fun a _ ↦
          sub_nonneg.mpr (Nat.floor_le (mul_nonneg (hgap_pos a).le (Nat.cast_nonneg _)))
      have hle_c : ∑ a ∈ Finset.univ.erase lastIdx,
          (gap a * (Q_tot : ℝ) - (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ)) ≤ (S : ℝ) := by
        have h1 : ∀ a ∈ Finset.univ.erase lastIdx,
            gap a * (Q_tot : ℝ) - (Nat.floor (gap a * (Q_tot : ℝ)) : ℝ) ≤ 1 := fun a _ ↦
          (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
        calc _ ≤ ∑ _ ∈ Finset.univ.erase lastIdx, (1 : ℝ) := Finset.sum_le_sum h1
          _ = ((Finset.univ.erase lastIdx).card : ℝ) := by simp
          _ ≤ (S : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin S)
      rw [abs_of_nonneg hnn]
      exact hle_c
  have hrun_err : ∀ idx : Fin S,
      |(2 * (k_fn idx : ℝ) * (hStar : ℝ)) - gap idx * (M : ℝ)| ≤
        2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ) := fun idx ↦ by
    have hM_eq : (M : ℝ) = (Q_tot : ℝ) * (2 * (hStar : ℝ)) + (D_tot : ℝ) := by
      exact_mod_cast hQ_tot_eq.symm
    have hsplit : (2 * (k_fn idx : ℝ) * (hStar : ℝ)) - gap idx * (M : ℝ) =
        (2 * (hStar : ℝ)) * ((k_fn idx : ℝ) - gap idx * (Q_tot : ℝ)) - gap idx * (D_tot : ℝ) := by
      rw [hM_eq]; ring
    rw [hsplit]
    calc |(2 * (hStar : ℝ)) * ((k_fn idx : ℝ) - gap idx * (Q_tot : ℝ)) - gap idx * (D_tot : ℝ)|
        ≤ |(2 * (hStar : ℝ)) * ((k_fn idx : ℝ) - gap idx * (Q_tot : ℝ))| +
            |gap idx * (D_tot : ℝ)| := abs_sub _ _
      _ = (2 * (hStar : ℝ)) * |(k_fn idx : ℝ) - gap idx * (Q_tot : ℝ)| +
            gap idx * (D_tot : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg
            (mul_nonneg (hgap_pos idx).le (Nat.cast_nonneg _))]
      _ ≤ 2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hk_err idx) (by positivity))
            (mul_le_of_le_one_left (Nat.cast_nonneg _) (hgap_le1 idx))
  let cnts : List ℕ := List.ofFn fun idx : Fin S ↦ 2 * k_fn idx
  have hcnts_len : cnts.length = S := List.length_ofFn
  have hdefs_len : defs.length = S := List.length_ofFn
  have hD_mem : ∀ D ∈ defs, Even D.length ∧ ∀ b ∈ D, 0 < b := fun D hD ↦ by
    rw [List.mem_ofFn] at hD
    obtain ⟨idx, rfl⟩ := hD
    exact ⟨hDn_ev idx, hDn_pos idx⟩
  have hK_mem : ∀ K ∈ cnts, Even K ∧ 2 ≤ K := fun K hK ↦ by
    rw [List.mem_ofFn] at hK
    obtain ⟨idx, rfl⟩ := hK
    exact ⟨⟨k_fn idx, by ring⟩, by have := (hk_lb idx).2; omega⟩
  have hB_sum : (modulatedBlocks hStar defs cnts).sum = M := by
    rw [modulatedBlocks_sum hStar (hdefs_len.trans hcnts_len.symm)]
    have hcsum : cnts.sum = 2 * Q_tot := by
      dsimp only [cnts]
      rw [List.sum_ofFn, ← Finset.mul_sum, hk_sum]
    change D_tot + cnts.sum * hStar = M
    rw [hcsum, show 2 * Q_tot * hStar = Q_tot * (2 * hStar) by ring, Nat.add_comm, hQ_tot_eq]
  let v_init : ZMod (2 * hStar) := r.toFun (xPt ⟨0, hS⟩)
  let t_target : ℕ := Nat.floor (xPt ⟨0, hS⟩ * (M : ℝ))
  let q_τ : ℕ := (min t_target (M - 2 * hStar)) / (2 * hStar)
  let τ_nat : ℕ := q_τ * (2 * hStar) + v_init.val
  have hM_4h : 4 * hStar + 1 ≤ M := (le_max_left _ _).trans hM_ge
  have hτ_lt : τ_nat < M := by
    have hq_le : q_τ * (2 * hStar) ≤ M - 2 * hStar :=
      (Nat.div_mul_le_self _ _).trans (min_le_right _ _)
    have hv_lt : v_init.val < 2 * hStar := ZMod.val_lt v_init
    dsimp only [τ_nat]; omega
  let τ : ZMod M := (τ_nat : ZMod M)
  have hτ_val : τ.val = τ_nat := ZMod.val_natCast_of_lt hτ_lt
  have hτ_mod : (τ.val : ZMod (2 * hStar)) = v_init := by
    rw [hτ_val]
    dsimp only [τ_nat]
    push_cast
    rw [show (2 : ZMod (2 * hStar)) * (hStar : ZMod (2 * hStar)) =
      ((2 * hStar : ℕ) : ZMod (2 * hStar)) by push_cast; ring, ZMod.natCast_self,
      mul_zero, zero_add, ZMod.natCast_zmod_val]
  have hτ_err : |(τ.val : ℝ) - xPt ⟨0, hS⟩ * (M : ℝ)| ≤ 4 * (hStar : ℝ) + 1 := by
    have hx0_nn : 0 ≤ xPt ⟨0, hS⟩ := (hxPt_Ioc ⟨0, hS⟩).1.le
    have hx0_le1 : xPt ⟨0, hS⟩ ≤ 1 := (hxPt_Ioc ⟨0, hS⟩).2
    have ht_le_M : t_target ≤ M := Nat.floor_le_of_le (mul_le_of_le_one_left
      (Nat.cast_nonneg _) hx0_le1)
    have hmin_ge : t_target - 2 * hStar ≤ min t_target (M - 2 * hStar) :=
      le_min (Nat.sub_le _ _) (Nat.sub_le_sub_right ht_le_M _)
    have hq_ge : min t_target (M - 2 * hStar) - 2 * hStar ≤ q_τ * (2 * hStar) := by
      have hdiv : q_τ * (2 * hStar) + min t_target (M - 2 * hStar) % (2 * hStar) =
          min t_target (M - 2 * hStar) := by
        dsimp only [q_τ]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod _ _
      have hmod := Nat.mod_lt (min t_target (M - 2 * hStar)) (by omega : 0 < 2 * hStar)
      omega
    have hq_le : q_τ * (2 * hStar) ≤ t_target :=
      (Nat.div_mul_le_self _ _).trans (min_le_left _ _)
    have hlo_n : t_target ≤ τ_nat + 4 * hStar := by dsimp only [τ_nat]; omega
    have hlo_r : xPt ⟨0, hS⟩ * (M : ℝ) - 1 < (t_target : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    have hhi_r : (t_target : ℝ) ≤ xPt ⟨0, hS⟩ * (M : ℝ) :=
      Nat.floor_le (mul_nonneg hx0_nn (Nat.cast_nonneg _))
    have hτ_hi : (τ_nat : ℝ) ≤ xPt ⟨0, hS⟩ * (M : ℝ) + 2 * (hStar : ℝ) := by
      have h1 : (q_τ * (2 * hStar) : ℝ) ≤ (t_target : ℝ) := by exact_mod_cast hq_le
      have h2 : (v_init.val : ℝ) ≤ 2 * (hStar : ℝ) := by
        exact_mod_cast (ZMod.val_lt v_init).le
      dsimp only [τ_nat]; push_cast; linarith
    have hτ_lo : xPt ⟨0, hS⟩ * (M : ℝ) - (4 * (hStar : ℝ) + 1) ≤ (τ_nat : ℝ) := by
      have h1 : (t_target : ℝ) ≤ (τ_nat : ℝ) + 4 * (hStar : ℝ) := by exact_mod_cast hlo_n
      linarith
    rw [hτ_val, abs_le]
    exact ⟨by linarith, by linarith⟩
  let B := modulatedBlocks hStar defs cnts
  let σ_M : ZMod M → Bool := fun i ↦ stateOfBlocks B (ZMod.cast (i - τ))
  have hrep_M : ∀ i : ZMod M, σ_M (i + τ) = stateOfBlocks B (ZMod.cast i) := fun i ↦ by
    dsimp only [σ_M]; rw [add_sub_cancel_right]
  have hE_M : renormalizedEnergy M p J hStar σ_M =
      renormalizedEnergy B.sum p J hStar (stateOfBlocks B) := by
    have hfun : (fun i : ZMod M ↦ σ_M (i + τ)) = fun i ↦ stateOfBlocks B (ZMod.cast i) :=
      funext hrep_M
    rw [renormalizedEnergy_apply, ← energy_translate M p J σ_M τ, hfun,
      energy_cast_eq hB_sum.symm, show (M : ℝ) = (B.sum : ℝ) by exact_mod_cast hB_sum.symm,
      renormalizedEnergy_apply]
  let m_min : ℕ := max M0_n K_dec
  have hm_min_pos : 0 < m_min := by
    have : 2 ≤ M0_n := by omega
    exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hm_min_le : ∀ K ∈ cnts, m_min ≤ K := fun K hK ↦ by
    rw [List.mem_ofFn] at hK
    obtain ⟨idx, rfl⟩ := hK
    exact (hk_lb idx).1
  obtain ⟨Ms, hMs_len, hMs_bd, hMs_est⟩ := hdec_n defs cnts (hdefs_len.trans hcnts_len.symm)
    (by rw [hdefs_len]; exact hS) hD_mem
    (fun K hK ↦ ⟨(hK_mem K hK).1, by have := (hK_mem K hK).2; omega⟩)
    le_rfl m_min hm_min_pos hm_min_le
  have hMs_S : Ms.length = S := hMs_len.trans hdefs_len
  have hdec_err_lt : C_n * (defs.length : ℝ) * (m_min : ℝ) ^ (1 - p) < α_err := by
    have hdist := hK_dec m_min (le_max_right M0_n K_dec)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hC_pos.le
      (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))] at hdist
    simpa [hdefs_len] using hdist
  have hzip_le : (List.zipWith (fun D M' ↦
        let Bs := singleDefectBlocks hStar D M'
        energy Bs.sum p J (stateOfBlocks Bs) - (Bs.sum : ℝ) * periodicEnergyPerSite p J hStar)
        defs Ms).sum ≤
      (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) + α_err := by
    let g : List ℕ → ℕ → ℝ := fun D M' ↦
      renormalizedEnergy (singleDefectBlocks hStar D M').sum p J hStar
        (stateOfBlocks (singleDefectBlocks hStar D M'))
    have hzip_eq : (List.zipWith (fun D M' ↦
          let Bs := singleDefectBlocks hStar D M'
          energy Bs.sum p J (stateOfBlocks Bs) -
            (Bs.sum : ℝ) * periodicEnergyPerSite p J hStar) defs Ms).sum =
        ∑ idx : Fin S, g (D_n idx) (Ms[idx.val]'(by rw [hMs_S]; exact idx.isLt)) := by
      have hlen_zip : (List.zipWith (fun D M' ↦ g D M') defs Ms).length = S := by
        rw [List.length_zipWith, hdefs_len, hMs_S, min_self]
      have hfn : List.zipWith (fun D M' ↦ g D M') defs Ms =
          List.ofFn fun idx : Fin S ↦
            g (D_n idx) (Ms[idx.val]'(by rw [hMs_S]; exact idx.isLt)) := by
        refine List.ext_getElem (by rw [hlen_zip, List.length_ofFn]) fun i h1 h2 ↦ ?_
        have hi_S : i < S := by rw [← hlen_zip]; exact h1
        simp [List.getElem_zipWith, List.getElem_ofFn, defs]
      simpa only [g, renormalizedEnergy_apply] using
        (congrArg List.sum hfn).trans List.sum_ofFn
    rw [hzip_eq]
    have hle_each : ∀ idx : Fin S,
        g (D_n idx) (Ms[idx.val]'(by rw [hMs_S]; exact idx.isLt)) ≤
          antiPhaseDensity p J hStar (j_seg idx) + ε_seg := fun idx ↦ by
      have hmem_M : Ms[idx.val]'(by rw [hMs_S]; exact idx.isLt) ∈ Ms := List.getElem_mem _
      have hM_ev := (hMs_bd _ hmem_M).1
      have hcnt_le : M0_n ≤ cnts.sum := by
        have h0 : 0 < cnts.length := by rw [hcnts_len]; exact hS
        have hmem0 : cnts[0]'h0 ∈ cnts := List.getElem_mem h0
        exact (le_max_left M0_n K_dec).trans
          ((hm_min_le _ hmem0).trans (List.le_sum_of_mem hmem0))
      have hM_ge : M0_fin idx ≤ Ms[idx.val]'(by rw [hMs_S]; exact idx.isLt) :=
        (hM0_n_ge idx).trans (hcnt_le.trans (hMs_bd _ hmem_M).2.1)
      exact hDn_en idx _ hM_ev hM_ge
    calc ∑ idx : Fin S, g (D_n idx) (Ms[idx.val]'(by rw [hMs_S]; exact idx.isLt))
        ≤ ∑ idx : Fin S, (antiPhaseDensity p J hStar (j_seg idx) + ε_seg) :=
          Finset.sum_le_sum fun idx _ ↦ hle_each idx
      _ = (∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx)) + (S : ℝ) * ε_seg := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) + α_err := by
          rw [hphi_sum_eq]
          dsimp only [ε_seg, α_err]
          have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
          field_simp [hS_ne]
  have hE_bound : renormalizedEnergy M p J hStar σ_M ≤
      (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) + 1 / ((n : ℝ) + 1) := by
    have habs := (abs_sub_le_iff.mp hMs_est).1
    rw [hE_M, renormalizedEnergy_apply]
    have hα2 : α_err + α_err = 1 / ((n : ℝ) + 1) := by
      dsimp only [α_err]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    linarith
  refine ⟨σ_M, hE_bound, defs, cnts, τ, hdefs_len, hcnts_len, hD_mem, hK_mem, hB_sum, hrep_M,
    fun idx ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_big : B_err * ((n : ℝ) + 1) < (M : ℝ) :=
    hN_pos_b.trans_le
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hM_ge)
  have hB_div : B_err / (M : ℝ) < 1 / ((n : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hM_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith
  have hseg_sum_nat : segmentOffset hStar defs cnts idx.val =
      ∑ i ∈ Finset.range idx.val,
        ((defs[i]?.elim [] id).sum + (cnts[i]?.elim 0 id) * hStar) :=
    segmentOffset_eq_range_sum hStar defs cnts idx.val (hdefs_len.trans hcnts_len.symm)
      (by rw [hdefs_len]; exact idx.isLt.le)
  have hseg_range : segmentOffset hStar defs cnts idx.val =
      ∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum + (2 * k_fn a) * hStar) := by
    rw [hseg_sum_nat]
    symm
    refine Finset.sum_bij (fun (a : Fin S) _ ↦ a.val)
      (fun a ha ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp ha).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans idx.isLt⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hi)⟩, rfl⟩)
      (fun a _ ↦ ?_)
    simp [defs, cnts, a.isLt]
  have hdef_idx : defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt) = D_n idx := by
    simp [defs]
  have hcnt_idx : cnts[idx.val]'(by rw [hcnts_len]; exact idx.isLt) = 2 * k_fn idx := by
    simp [cnts]
  have hD_part_le :
      (∑ a ∈ Finset.univ.filter (· < idx), (D_n a).sum) + (D_n idx).sum ≤ D_tot := by
    rw [hD_tot_eq]
    have hflt : Finset.univ.filter (· < idx) ∪ {idx} ⊆ Finset.univ := Finset.subset_univ _
    have hdisj : Disjoint (Finset.univ.filter (· < idx)) {idx} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      exact fun h ↦ (lt_irrefl idx h.2)
    calc (∑ a ∈ Finset.univ.filter (· < idx), (D_n a).sum) + (D_n idx).sum
        = ∑ a ∈ (Finset.univ.filter (· < idx) ∪ {idx}), (D_n a).sum := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
      _ ≤ ∑ a : Fin S, (D_n a).sum :=
            Finset.sum_le_sum_of_subset hflt
  have hlo_tight : |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
      ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) -
      xPt idx * (M : ℝ)| ≤
      (4 * (hStar : ℝ) + 1 + (D_tot : ℝ)) +
        (S : ℝ) * (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ)) := by
    rw [hdef_idx, hseg_range, ← hgap_partial idx, add_mul, Finset.sum_mul]
    simp only [Int.cast_add, Int.cast_natCast]
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.sum_add_distrib]
    have hdiff_eq :
        ((τ.val : ℝ) + ((∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum : ℝ)) +
          ∑ a ∈ Finset.univ.filter (· < idx), 2 * (k_fn a : ℝ) * (hStar : ℝ)) +
          ((D_n idx).sum : ℝ)) -
          (xPt ⟨0, hS⟩ * (M : ℝ) + ∑ a ∈ Finset.univ.filter (· < idx), gap a * (M : ℝ)) =
        ((τ.val : ℝ) - xPt ⟨0, hS⟩ * (M : ℝ)) +
          ((∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum : ℝ)) + ((D_n idx).sum : ℝ)) +
          ∑ a ∈ Finset.univ.filter (· < idx),
            (2 * (k_fn a : ℝ) * (hStar : ℝ) - gap a * (M : ℝ)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff_eq]
    have hD_r : (∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum : ℝ)) + ((D_n idx).sum : ℝ) ≤
        (D_tot : ℝ) := by exact_mod_cast hD_part_le
    have hD_nn : 0 ≤ (∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum : ℝ)) +
        ((D_n idx).sum : ℝ) := by
      positivity
    have hsum_err : |∑ a ∈ Finset.univ.filter (· < idx),
          (2 * (k_fn a : ℝ) * (hStar : ℝ) - gap a * (M : ℝ))| ≤
        (S : ℝ) * (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ)) := by
      calc |∑ a ∈ Finset.univ.filter (· < idx),
              (2 * (k_fn a : ℝ) * (hStar : ℝ) - gap a * (M : ℝ))|
          ≤ ∑ a ∈ Finset.univ.filter (· < idx),
              |2 * (k_fn a : ℝ) * (hStar : ℝ) - gap a * (M : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.univ.filter (· < idx),
              (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ)) :=
            Finset.sum_le_sum fun a _ ↦ hrun_err a
        _ = ((Finset.univ.filter (· < idx)).card : ℝ) *
              (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S : ℝ) * (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin S)
    calc |((τ.val : ℝ) - xPt ⟨0, hS⟩ * (M : ℝ)) +
            ((∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum : ℝ)) +
              ((D_n idx).sum : ℝ)) +
            ∑ a ∈ Finset.univ.filter (· < idx),
              (2 * (k_fn a : ℝ) * (hStar : ℝ) - gap a * (M : ℝ))|
        ≤ |((τ.val : ℝ) - xPt ⟨0, hS⟩ * (M : ℝ)) +
            ((∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum : ℝ)) +
              ((D_n idx).sum : ℝ))| +
            |∑ a ∈ Finset.univ.filter (· < idx),
              (2 * (k_fn a : ℝ) * (hStar : ℝ) - gap a * (M : ℝ))| := abs_add_le _ _
      _ ≤ (|(τ.val : ℝ) - xPt ⟨0, hS⟩ * (M : ℝ)| +
            |(∑ a ∈ Finset.univ.filter (· < idx), ((D_n a).sum : ℝ)) +
              ((D_n idx).sum : ℝ)|) +
            (S : ℝ) * (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ)) :=
          add_le_add (abs_add_le _ _) hsum_err
      _ ≤ (4 * (hStar : ℝ) + 1 + (D_tot : ℝ)) +
            (S : ℝ) * (2 * (hStar : ℝ) * (S : ℝ) + (D_tot : ℝ)) := by
          rw [abs_of_nonneg hD_nn]; linarith [hτ_err, hD_r]
  have hlo_num_err : |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
      ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) -
      xPt idx * (M : ℝ)| ≤ B_err :=
    hlo_tight.trans (by dsimp only [B_err]; nlinarith)
  have hhi_num_err : |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
      ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) +
      (((cnts[idx.val]'(by rw [hcnts_len]; exact idx.isLt) * hStar : ℕ) : ℤ)) : ℤ) : ℝ) -
      gPt (idx.val + 1) * (M : ℝ)| ≤ B_err := by
    have hg_eq : gPt (idx.val + 1) = xPt idx + gap idx := hg_eq_fn idx
    have hsplit : (((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
          ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) +
          (((cnts[idx.val]'(by rw [hcnts_len]; exact idx.isLt) * hStar : ℕ) : ℤ)) : ℤ) : ℝ) -
        gPt (idx.val + 1) * (M : ℝ) =
      ((((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
          ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) -
          xPt idx * (M : ℝ)) + (2 * (k_fn idx : ℝ) * (hStar : ℝ) - gap idx * (M : ℝ)) := by
      rw [hg_eq, add_mul, hcnt_idx]
      simp only [Int.cast_add, Int.cast_natCast]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hsplit]
    calc _ ≤ |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
              ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) -
              xPt idx * (M : ℝ)| +
            |2 * (k_fn idx : ℝ) * (hStar : ℝ) - gap idx * (M : ℝ)| := abs_add_le _ _
      _ ≤ B_err := by
          have := hrun_err idx
          dsimp only [B_err]; linarith
  have hdiv_abs : ∀ a b : ℝ, |a / (M : ℝ) - b| = |a - b * (M : ℝ)| / (M : ℝ) := fun a b ↦ by
    rw [show a / (M : ℝ) - b = (a - b * (M : ℝ)) / (M : ℝ) by field_simp,
      abs_div, abs_of_pos hM_pos]
  refine ⟨?_, ?_, ?_⟩
  · calc |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
            (((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) : ℤ) : ℤ) : ℝ) /
            (M : ℝ) - xPt idx|
        = |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
            ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) -
            xPt idx * (M : ℝ)| / (M : ℝ) := hdiv_abs _ _
      _ ≤ B_err / (M : ℝ) := div_le_div_of_nonneg_right hlo_num_err hM_pos.le
      _ < 1 / ((n : ℝ) + 1) := hB_div
  · calc |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
            ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) +
            (((cnts[idx.val]'(by rw [hcnts_len]; exact idx.isLt) * hStar : ℕ) : ℤ)) : ℤ) : ℝ) /
            (M : ℝ) - gPt (idx.val + 1)|
        = |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
            ((defs[idx.val]'(by rw [hdefs_len]; exact idx.isLt)).sum : ℤ) +
            (((cnts[idx.val]'(by rw [hcnts_len]; exact idx.isLt) * hStar : ℕ) : ℤ)) : ℤ) : ℝ) -
            gPt (idx.val + 1) * (M : ℝ)| / (M : ℝ) := hdiv_abs _ _
      _ ≤ B_err / (M : ℝ) := div_le_div_of_nonneg_right hhi_num_err hM_pos.le
      _ < 1 / ((n : ℝ) + 1) := hB_div
  · simp only [Int.cast_add, Int.cast_natCast]
    rw [hdef_idx, hseg_range, hτ_mod, hDn_mod idx]
    have hcast_seg : (↑(∑ a ∈ Finset.univ.filter (· < idx),
          ((D_n a).sum + 2 * k_fn a * hStar)) : ZMod (2 * hStar)) =
        ∑ a ∈ Finset.univ.filter (· < idx), j_seg a := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Nat.cast_add]
      have hzero : ((2 * k_fn a * hStar : ℕ) : ZMod (2 * hStar)) = 0 := by
        rw [show 2 * k_fn a * hStar = k_fn a * (2 * hStar) by ring, Nat.cast_mul,
          ZMod.natCast_self, mul_zero]
      rw [hzero, add_zero, hDn_mod a]
    rw [hcast_seg, ← hseg_val idx, add_assoc]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hflt : (Finset.univ.filter fun a : Fin S ↦ a ≤ idx) =
        insert idx (Finset.univ.filter fun a : Fin S ↦ a < idx) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hnotmem : idx ∉ Finset.univ.filter (fun a : Fin S ↦ a < idx) := by
      simp
    rw [hflt, Finset.sum_insert hnotmem, add_comm]

/-- Sequential recovery construction: for every `r : TwistedStepProfile (2 * hStar) j` and every
`N m → ∞` with `(N m : ZMod (2 * hStar)) = j`, there exists a sequence of spin states
`σ m : ZMod (N m) → Bool` converging to `r` on compact subintervals (`ConvergesToPhaseProfile`,
and hence in `L^1` and `L^q` for `1 ≤ q`) such that `limsup F_{N m}(σ m) ≤ F^j_∞(r)`. -/
theorem gamma_recovery_spinSeq {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (r : TwistedStepProfile (2 * hStar) j) :
    ∃ σ : ∀ m, ZMod (N m) → Bool,
      ConvergesToPhaseProfile hN_mod σ r ∧
      limsup (fun m ↦ (renormalizedEnergy (N m) p J hStar (σ m) : EReal)) atTop ≤
        limitFunctional p J hStar j r := by
  classical
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  by_cases hempty : r.jumpPoints = ∅
  · exact gamma_recovery_jumpPoints_empty hp hregime hmin hN_mod r hempty
  have hne_pts : r.jumpPoints.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let xs : List ℝ := r.jumpPoints.sort (· ≤ ·)
  have hne : xs ≠ [] := by
    obtain ⟨x₀, hx₀⟩ := hne_pts
    exact List.ne_nil_of_mem ((r.jumpPoints.mem_sort (· ≤ ·)).mpr hx₀)
  have hS : 0 < xs.length := List.length_pos_of_ne_nil hne
  let S : ℕ := xs.length
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have hpw : xs.Pairwise (· < ·) :=
    ((r.jumpPoints.pairwise_sort (· ≤ ·)).and (r.jumpPoints.sort_nodup (· ≤ ·))).imp
      fun {_ _} h ↦ lt_of_le_of_ne h.1 h.2
  have hmem : ∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
    r.jumpPoints_subset_Ioc ((r.jumpPoints.mem_sort (· ≤ ·)).mp hx)
  let xPt : Fin S → ℝ := fun idx ↦ xs[idx.val]
  have hxPt_Ioc : ∀ idx : Fin S, xPt idx ∈ Set.Ioc (0 : ℝ) 1 := fun idx ↦
    hmem _ (List.getElem_mem idx.isLt)
  have hxPt_lt : ∀ {a b : Fin S}, a < b → xPt a < xPt b := fun {a b} hab ↦
    List.pairwise_iff_getElem.mp hpw a.val b.val ((Fin.lt_def.mp hab).trans b.isLt) b.isLt
      (Fin.lt_def.mp hab)
  let j_seg : Fin S → ZMod (2 * hStar) := fun idx ↦ r.jumpSize (xPt idx)
  have hj_sum : (∑ idx : Fin S, j_seg idx) = j := by
    have hnodup : xs.Nodup := r.jumpPoints.sort_nodup (· ≤ ·)
    have hsum_xs : (xs.map r.jumpSize).sum = ∑ x ∈ r.jumpPoints, r.jumpSize x := by
      rw [← List.sum_toFinset _ hnodup]
      congr 1
      ext x
      rw [List.mem_toFinset, r.jumpPoints.mem_sort]
    have hfin_eq : (∑ idx : Fin S, j_seg idx) = (xs.map r.jumpSize).sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp [S]) fun i h1 h2 ↦ by simp [j_seg, xPt]
    rw [hfin_eq, hsum_xs, twisted_jump_sum_eq r]
  have hphi_sum_eq : (∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx)) =
      ∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x) := by
    have hnodup : xs.Nodup := r.jumpPoints.sort_nodup (· ≤ ·)
    have hsum_xs : (xs.map fun x ↦ antiPhaseDensity p J hStar (r.jumpSize x)).sum =
        ∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x) := by
      rw [← List.sum_toFinset _ hnodup]
      congr 1
      ext x
      rw [List.mem_toFinset, r.jumpPoints.mem_sort]
    have hfin_eq : (∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx)) =
        (xs.map fun x ↦ antiPhaseDensity p J hStar (r.jumpSize x)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp [S]) fun i h1 h2 ↦ by simp [j_seg, xPt]
    exact hfin_eq.trans hsum_xs
  have hno_jump_btwn : ∀ (idx : Fin S) (hnext : idx.val + 1 < S),
      ∀ y ∈ Set.Ioo (xPt idx) (xPt ⟨idx.val + 1, hnext⟩), y ∉ r.jumpPoints := by
    intro idx hnext y hy hyJ
    have hy_xs : y ∈ xs := (r.jumpPoints.mem_sort (· ≤ ·)).mpr hyJ
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy_xs
    have hlt1 : idx.val < m := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hle) with rfl | hgt
      · exact (lt_irrefl _ hy.1).elim
      · have := List.pairwise_iff_getElem.mp hpw m idx.val (hgt.trans idx.isLt) idx.isLt hgt
        linarith [hy.1]
    have hlt2 : m < idx.val + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hle) with rfl | hgt
      · exact (lt_irrefl _ hy.2).elim
      · have := List.pairwise_iff_getElem.mp hpw (idx.val + 1) m hnext hm hgt
        linarith [hy.2]
    omega
  have hr_right_step : ∀ (idx : Fin S) (hnext : idx.val + 1 < S),
      r.rightLim (xPt idx) = r.toFun (xPt ⟨idx.val + 1, hnext⟩) := fun idx hnext ↦ by
    have hconst := r.eq_on_Ioc_of_disjoint_jumpPoints (hxPt_Ioc idx).1.le
      (hxPt_lt (show idx < ⟨idx.val + 1, hnext⟩ by simp [Fin.lt_def]))
      (hxPt_Ioc ⟨idx.val + 1, hnext⟩).2 (hno_jump_btwn idx hnext)
    obtain ⟨δ, hδ_pos, hspec⟩ := r.rightLim_spec (xPt idx)
    let y := min (xPt ⟨idx.val + 1, hnext⟩) (xPt idx + δ / 2)
    have hy_lo : xPt idx < y := lt_min
      (hxPt_lt (show idx < ⟨idx.val + 1, hnext⟩ by simp [Fin.lt_def])) (by linarith)
    have hy_hi : y ≤ xPt ⟨idx.val + 1, hnext⟩ := min_le_left _ _
    have hy_d : y ≤ xPt idx + δ := (min_le_right _ _).trans (by linarith)
    rw [← hspec y hy_lo hy_d, hconst y ⟨hy_lo, hy_hi⟩]
  have hseg_val : ∀ idx : Fin S,
      r.toFun (xPt ⟨0, hS⟩) + (∑ a : Fin S, if a ≤ idx then j_seg a else 0) =
        r.rightLim (xPt idx) := by
    intro idx
    have hind : ∀ (k : ℕ) (hk : k < S),
        r.toFun (xPt ⟨0, hS⟩) + (∑ a : Fin S, if a ≤ ⟨k, hk⟩ then j_seg a else 0) =
          r.rightLim (xPt ⟨k, hk⟩) := fun k ↦ by
      induction k with
      | zero =>
        intro hk
        have hflt : (∑ a : Fin S, if a ≤ ⟨0, hk⟩ then j_seg a else 0) = j_seg ⟨0, hk⟩ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hsub : (Finset.univ.filter fun a : Fin S ↦ a ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.le_def]
            omega
          rw [hsub, Finset.sum_singleton]
        rw [hflt]
        dsimp only [j_seg]
        rw [TwistedStepProfile.jumpSize_apply]
        ring
      | succ k ih =>
        intro hk
        have hk0 : k < S := Nat.lt_of_succ_lt hk
        have ihk := ih hk0
        have hsplit : (∑ a : Fin S, if a ≤ ⟨k + 1, hk⟩ then j_seg a else 0) =
            (∑ a : Fin S, if a ≤ ⟨k, hk0⟩ then j_seg a else 0) + j_seg ⟨k + 1, hk⟩ := by
          simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hset : (Finset.univ.filter fun a : Fin S ↦ a ≤ ⟨k + 1, hk⟩) =
              insert ⟨k + 1, hk⟩ (Finset.univ.filter fun a : Fin S ↦ a ≤ ⟨k, hk0⟩) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.le_def]
            omega
          have hnotmem : (⟨k + 1, hk⟩ : Fin S) ∉
              (Finset.univ.filter fun a : Fin S ↦ a ≤ ⟨k, hk0⟩) := by
            simp [Fin.le_def]
          rw [hset, Finset.sum_insert hnotmem, add_comm]
        rw [hsplit, ← add_assoc, ihk, hr_right_step ⟨k, hk0⟩ hk]
        dsimp only [j_seg]
        rw [TwistedStepProfile.jumpSize_apply]
        ring
    exact hind idx.val idx.isLt
  have hr_seg_eq : ∀ (idx : Fin S), ∀ y : ℝ,
      xPt idx < y →
      y < (if hnext : idx.val + 1 < S then xPt ⟨idx.val + 1, hnext⟩ else xPt ⟨0, hS⟩ + 1) →
      r.toFun y = r.rightLim (xPt idx) := by
    intro idx y hy_lo hy_hi
    by_cases hnext : idx.val + 1 < S
    · simp only [hnext, ↓reduceDIte] at hy_hi
      have hconst := r.eq_on_Ioc_of_disjoint_jumpPoints (hxPt_Ioc idx).1.le
        (hxPt_lt (show idx < ⟨idx.val + 1, hnext⟩ by simp [Fin.lt_def]))
        (hxPt_Ioc ⟨idx.val + 1, hnext⟩).2 (hno_jump_btwn idx hnext)
      rw [hconst y ⟨hy_lo, hy_hi.le⟩, ← hr_right_step idx hnext]
    · simp only [hnext, ↓reduceDIte] at hy_hi
      by_cases hy1 : y ≤ 1
      · have hno_hi : ∀ z ∈ Set.Ioo (xPt idx) 1, z ∉ r.jumpPoints := fun z hz hzJ ↦ by
          obtain ⟨m, hm, hmz⟩ :=
            List.mem_iff_getElem.mp ((r.jumpPoints.mem_sort (· ≤ ·)).mpr hzJ)
          have hmS : m < S := hm
          rcases Nat.lt_or_ge m idx.val with hlt | hge
          · have := List.pairwise_iff_getElem.mp hpw m idx.val (hlt.trans idx.isLt) idx.isLt hlt
            linarith [hz.1]
          · have hm_eq : m = idx.val := by omega
            subst hm_eq
            linarith [hz.1]
        have hx_lt1 : xPt idx < 1 := hy_lo.trans_le hy1
        have hconst := r.eq_on_Ioc_of_disjoint_jumpPoints (hxPt_Ioc idx).1.le hx_lt1 le_rfl
          hno_hi
        obtain ⟨δ, _, hspec⟩ := r.rightLim_spec (xPt idx)
        let w := min 1 (xPt idx + δ / 2)
        have hw_lo : xPt idx < w := lt_min hx_lt1 (by linarith)
        have hw_hi : w ≤ 1 := min_le_left _ _
        have hw_d : w ≤ xPt idx + δ := (min_le_right _ _).trans (by linarith)
        rw [hconst y ⟨hy_lo, hy1⟩, ← hconst w ⟨hw_lo, hw_hi⟩, hspec w hw_lo hw_d]
      · have h1_lt : 1 < y := lt_of_not_ge hy1
        have hno_lo : ∀ z ∈ Set.Ioo 0 (xPt ⟨0, hS⟩), z ∉ r.jumpPoints := fun z hz hzJ ↦ by
          obtain ⟨m, hm, hmz⟩ :=
            List.mem_iff_getElem.mp ((r.jumpPoints.mem_sort (· ≤ ·)).mpr hzJ)
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · linarith [hz.2]
          · have := List.pairwise_iff_getElem.mp hpw 0 m hS hm hm_pos
            linarith [hz.2]
        have hconst := r.eq_on_Ioc_of_disjoint_jumpPoints le_rfl (hxPt_Ioc ⟨0, hS⟩).1
          (hxPt_Ioc ⟨0, hS⟩).2 hno_lo
        have hy_sub : y - 1 ∈ Set.Ioc 0 (xPt ⟨0, hS⟩) := ⟨by linarith, by linarith⟩
        have htw : r.toFun y = r.toFun (xPt ⟨0, hS⟩) + j := by
          rw [show y = (y - 1) + 1 by ring, r.twist_add_one, hconst (y - 1) hy_sub]
        have hsum_last := hseg_val idx
        have hall : (∑ a : Fin S, if a ≤ idx then j_seg a else 0) = j := by
          rw [← hj_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hale : a ≤ idx := Fin.le_def.mpr (by omega)
          simp [hale]
        rw [hall] at hsum_last
        exact htw.trans hsum_last
  let gPt : ℕ → ℝ := fun i ↦ if h : i < S then xPt ⟨i, h⟩ else xPt ⟨0, hS⟩ + 1
  let gap : Fin S → ℝ := fun idx ↦ gPt (idx.val + 1) - gPt idx.val
  have hgap_pos : ∀ idx : Fin S, 0 < gap idx := fun idx ↦ by
    dsimp only [gap, gPt]
    simp only [idx.isLt, ↓reduceDIte]
    split_ifs with hnext
    · exact sub_pos.mpr (hxPt_lt (show idx < ⟨idx.val + 1, hnext⟩ by simp [Fin.lt_def]))
    · have h1 := (hxPt_Ioc idx).2
      have h0 := (hxPt_Ioc ⟨0, hS⟩).1
      linarith
  have hgap_sum : (∑ idx : Fin S, gap idx) = 1 := by
    dsimp only [gap]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ gPt (i + 1) - gPt i) S, Finset.sum_range_sub gPt S]
    have h0S : 0 < S := hS
    simp only [gPt, lt_irrefl, ↓reduceDIte, h0S]
    ring
  have hgap_le1 : ∀ idx : Fin S, gap idx ≤ 1 := fun idx ↦ by
    rw [← hgap_sum]
    exact Finset.single_le_sum (fun a _ ↦ (hgap_pos a).le) (Finset.mem_univ idx)
  have hgap_partial : ∀ idx : Fin S,
      xPt ⟨0, hS⟩ + (∑ a ∈ Finset.univ.filter (· < idx), gap a) = xPt idx := fun idx ↦ by
    have hbij : (∑ a ∈ Finset.univ.filter (· < idx), gap a) =
        ∑ i ∈ Finset.range idx.val, (gPt (i + 1) - gPt i) := by
      refine Finset.sum_bij (fun a _ ↦ a.val)
        (fun a ha ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp ha).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans idx.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hi)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_range_sub gPt idx.val]
    have h0S : 0 < S := hS
    simp only [gPt, idx.isLt, h0S, ↓reduceDIte]
    ring
  let g_min : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
  have hg_min_pos : 0 < g_min := by
    obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty gap
    dsimp only [g_min]
    rw [hidx]
    exact hgap_pos idx
  have hg_min_le : ∀ idx : Fin S, g_min ≤ gap idx := fun idx ↦
    Finset.inf'_le gap (Finset.mem_univ idx)
  have hg_eq_fn : ∀ idx : Fin S, gPt (idx.val + 1) = xPt idx + gap idx := fun idx ↦ by
    dsimp only [gap, gPt]; simp [idx.isLt]
  have hstage_exists := gamma_recovery_stage hp hJ hregime huniq r hS xPt hxPt_Ioc j_seg hj_sum
    hphi_sum_eq hseg_val gPt gap hgap_pos hgap_sum hgap_le1 hgap_partial hg_eq_fn g_min hg_min_pos
    hg_min_le
  choose N_thresh hN_4h hstage_spec using hstage_exists
  let m_cut : ℕ → ℕ := cutSeq N hN_top N_thresh
  have hm_cut_mono : StrictMono m_cut := cutSeq_strictMono N hN_top N_thresh
  have hm_cut_spec : ∀ n m, m_cut n ≤ m → N_thresh n ≤ N m := cutSeq_spec N hN_top N_thresh
  let stageIdx : ℕ → ℕ := fun m ↦
    if h0 : m_cut 0 ≤ m then
      ((Finset.range (m + 1)).filter fun n ↦ m_cut n ≤ m).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), h0⟩⟩
    else 0
  have hstage_ge : ∀ {n m : ℕ}, m_cut n ≤ m → n ≤ stageIdx m := fun {n m} hmn ↦ by
    have h0 : m_cut 0 ≤ m := (hm_cut_mono.monotone (Nat.zero_le n)).trans hmn
    have hn_le_m : n ≤ m := (hm_cut_mono.id_le n).trans hmn
    have hmem : n ∈ (Finset.range (m + 1)).filter fun k ↦ m_cut k ≤ m :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmn⟩
    simp only [stageIdx, h0, ↓reduceDIte]
    exact Finset.le_max' _ n hmem
  have hstage_cut : ∀ {m : ℕ}, m_cut 0 ≤ m → m_cut (stageIdx m) ≤ m := fun {m} h0 ↦ by
    simp only [stageIdx, h0, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem
      ((Finset.range (m + 1)).filter fun n ↦ m_cut n ≤ m)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), h0⟩⟩)).2
  have hex_tail : ∀ m : ℕ, m_cut 0 ≤ m → ∃ σ_m : ZMod (N m) → Bool,
      renormalizedEnergy (N m) p J hStar σ_m ≤
        (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) +
          1 / ((stageIdx m : ℝ) + 1) ∧
      ∃ (defs : List (List ℕ)) (cnts : List ℕ) (τ : ZMod (N m))
          (hd : defs.length = S) (hc : cnts.length = S),
        (∀ D ∈ defs, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
        (∀ K ∈ cnts, Even K ∧ 2 ≤ K) ∧
        (modulatedBlocks hStar defs cnts).sum = N m ∧
        (∀ i : ZMod (N m), σ_m (i + τ) =
          stateOfBlocks (modulatedBlocks hStar defs cnts) (ZMod.cast i)) ∧
        (∀ idx : Fin S,
          |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
            (((defs[idx.val]'(by rw [hd]; exact idx.isLt)).sum : ℤ) : ℤ) : ℤ) : ℝ) /
              (N m : ℝ) - xPt idx| < 1 / ((stageIdx m : ℝ) + 1) ∧
          |(((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
            ((defs[idx.val]'(by rw [hd]; exact idx.isLt)).sum : ℤ) +
            (((cnts[idx.val]'(by rw [hc]; exact idx.isLt) * hStar : ℕ) : ℤ)) : ℤ) : ℝ) /
              (N m : ℝ) - gPt (idx.val + 1)| < 1 / ((stageIdx m : ℝ) + 1) ∧
          (((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
            ((defs[idx.val]'(by rw [hd]; exact idx.isLt)).sum : ℤ) : ℤ) :
              ZMod (2 * hStar)) =
            r.rightLim (xPt idx)) := fun m hm0 ↦
    hstage_spec (stageIdx m) (N m) (hm_cut_spec _ _ (hstage_cut hm0)) (hN_mod m)
  let σ : ∀ m, ZMod (N m) → Bool := fun m ↦
    if h0 : m_cut 0 ≤ m then Classical.choose (hex_tail m h0) else fun _ ↦ true
  refine ⟨σ, ?_, ?_⟩
  · rw [convergesToPhaseProfile_def]
    refine ⟨xs, hne, hpw, hmem, fun k a b hlo hab hhi ↦ ?_⟩
    let idx : Fin S :=
      if hk0 : k.val = 0 then ⟨S - 1, Nat.sub_lt hS Nat.one_pos⟩ else ⟨k.val - 1, by omega⟩
    let shift : ℝ := if k.val = 0 then 1 else 0
    have ha'_lo : xPt idx < a + shift := by
      by_cases hk0 : k.val = 0
      · have hidx_v : idx = ⟨S - 1, Nat.sub_lt hS Nat.one_pos⟩ := by
          dsimp only [idx]; split_ifs; rfl
        have hs1 : shift = 1 := by dsimp only [shift]; split_ifs; rfl
        have hlo' : xs[xs.length - 1] - 1 < a := by
          split_ifs at hlo; exact hlo
        rw [hidx_v, hs1]
        change xs[S - 1] < a + 1
        linarith
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hk1 : k.val - 1 < S := by have := k.isLt; omega
        have hidx_v : idx = ⟨k.val - 1, hk1⟩ := by
          dsimp only [idx]; split_ifs; rfl
        have hs0 : shift = 0 := by dsimp only [shift]; split_ifs; rfl
        have hlo' : xs[k.val - 1] < a := by
          split_ifs at hlo; exact hlo
        rw [hidx_v, hs0, add_zero]
        exact hlo'
    have hgPt_S : gPt S = xPt ⟨0, hS⟩ + 1 := by
      dsimp only [gPt]
      split_ifs with h
      · exact absurd h (lt_irrefl S)
      · rfl
    have hgPt_lt : ∀ i (hi : i < S), gPt i = xPt ⟨i, hi⟩ := fun i hi ↦ by
      dsimp only [gPt]
      split_ifs
      rfl
    have hb'_hi : b + shift < gPt (idx.val + 1) := by
      by_cases hk0 : k.val = 0
      · have h0S : 0 < S := hS
        have hidx_eq : idx.val + 1 = S := by
          dsimp only [idx]; split_ifs; exact Nat.sub_add_cancel h0S
        have hs1 : shift = 1 := by dsimp only [shift]; split_ifs; rfl
        have hx0_eq : xs[k.val] = xPt ⟨0, hS⟩ := congrArg xPt (Fin.ext hk0)
        rw [hidx_eq, hgPt_S, hs1]
        linarith [hhi, hx0_eq]
      · have hidx_eq : idx.val + 1 = k.val := by
          dsimp only [idx]; split_ifs; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        have hk_S : k.val < S := k.isLt
        have hs0 : shift = 0 := by dsimp only [shift]; split_ifs; rfl
        rw [hidx_eq, hgPt_lt k.val hk_S, hs0, add_zero]
        exact hhi
    let margin : ℝ := min (a + shift - xPt idx) (gPt (idx.val + 1) - (b + shift))
    have hmargin_pos : 0 < margin := lt_min (sub_pos.mpr ha'_lo) (sub_pos.mpr hb'_hi)
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hmargin_pos
    rw [eventually_atTop]
    refine ⟨max (m_cut 0) (m_cut n₀), fun m hm y hy ↦ ?_⟩
    have hm0 : m_cut 0 ≤ m := (le_max_left _ _).trans hm
    have hmn₀ : m_cut n₀ ≤ m := (le_max_right _ _).trans hm
    have hn_le : n₀ ≤ stageIdx m := hstage_ge hmn₀
    have h1_lt : 1 / ((stageIdx m : ℝ) + 1) < margin := by
      have hdiv_le : 1 / ((stageIdx m : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_le 1)
      exact hdiv_le.trans_lt hn₀
    have hspec := Classical.choose_spec (hex_tail m hm0)
    have hσ_eq : σ m = Classical.choose (hex_tail m hm0) := by
      simp only [σ, hm0, ↓reduceDIte]
    obtain ⟨_, defs, cnts, τ, hlen_d, hlen_c, hD_m, hK_m, hsum_m, hrep_m, hseg_m⟩ := hspec
    obtain ⟨hlo_err, hhi_err, hmod_eq⟩ := hseg_m idx
    have hmargin_lo : 1 / ((stageIdx m : ℝ) + 1) < a + shift - xPt idx :=
      h1_lt.trans_le (min_le_left _ _)
    have hmargin_hi : 1 / ((stageIdx m : ℝ) + 1) < gPt (idx.val + 1) - (b + shift) :=
      h1_lt.trans_le (min_le_right _ _)
    have hy'_seg : y + shift ∈ Set.Ioc
        ((((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
          ((defs[idx.val]'(by rw [hlen_d]; exact idx.isLt)).sum : ℤ) : ℤ) : ℝ) / (N m : ℝ))
        ((((τ.val : ℤ) + (segmentOffset hStar defs cnts idx.val : ℤ) +
          ((defs[idx.val]'(by rw [hlen_d]; exact idx.isLt)).sum : ℤ) +
          ((cnts[idx.val]'(by rw [hlen_c]; exact idx.isLt) * hStar : ℕ) : ℤ) : ℤ) : ℝ) /
            (N m : ℝ)) := by
      have hlo_abs := (abs_lt.mp hlo_err).2
      have hhi_abs := (abs_lt.mp hhi_err).1
      refine ⟨?_, ?_⟩
      · have : (a + shift) ≤ y + shift := add_le_add hy.1 le_rfl
        linarith
      · have : y + shift ≤ b + shift := add_le_add hy.2 le_rfl
        linarith
    have hprof_seg := phaseProfile_eq_on_modulatedBlocks_segment (hStar := hStar)
      (hlen_d.trans hlen_c.symm) hD_m
      (fun K hKm ↦ ⟨(hK_m K hKm).1, by have := (hK_m K hKm).2; omega⟩)
      hsum_m hrep_m (idx := idx.val) (by rw [hlen_d]; exact idx.isLt) hy'_seg
    rw [← hσ_eq] at hprof_seg
    rw [hmod_eq] at hprof_seg
    have hy'_r_lo : xPt idx < y + shift := ha'_lo.trans_le (add_le_add hy.1 le_rfl)
    have hy'_r_hi : y + shift <
        (if hnext : idx.val + 1 < S then xPt ⟨idx.val + 1, hnext⟩ else xPt ⟨0, hS⟩ + 1) := by
      have h1 : y + shift < gPt (idx.val + 1) :=
        (add_le_add hy.2 le_rfl).trans_lt hb'_hi
      simpa [gPt] using h1
    have hr_eq := hr_seg_eq idx (y + shift) hy'_r_lo hy'_r_hi
    by_cases hk0 : k.val = 0
    · simp only [shift, hk0, ↓reduceIte] at hprof_seg hr_eq
      have htw_p := ((phaseProfile hStar (σ m)).castTwist (hN_mod m)).twist_add_one y
      have htw_r := r.twist_add_one y
      rw [TwistedStepProfile.castTwist_toFun_apply, TwistedStepProfile.castTwist_toFun_apply,
        hprof_seg] at htw_p
      rw [hr_eq] at htw_r
      rw [TwistedStepProfile.castTwist_toFun_apply]
      exact add_right_cancel (htw_p.symm.trans htw_r)
    · simp only [shift, hk0, ↓reduceIte, add_zero] at hprof_seg hr_eq
      rw [TwistedStepProfile.castTwist_toFun_apply, hprof_seg, hr_eq]
  · rw [limitFunctional_def]
    let L : ℝ := ∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)
    let yLim : EReal := limsup (fun m ↦ (renormalizedEnergy (N m) p J hStar (σ m) : EReal)) atTop
    have hy_bd : ∀ ε : ℝ, 0 < ε → yLim ≤ ((L + ε : ℝ) : EReal) := fun ε hε ↦ by
      obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
      have hev_le : ∀ᶠ m in atTop,
          (renormalizedEnergy (N m) p J hStar (σ m) : EReal) ≤ ((L + ε : ℝ) : EReal) := by
        rw [eventually_atTop]
        refine ⟨max (m_cut 0) (m_cut n₀), fun m hm ↦ ?_⟩
        have hm0 : m_cut 0 ≤ m := (le_max_left _ _).trans hm
        have hmn₀ : m_cut n₀ ≤ m := (le_max_right _ _).trans hm
        have hn_le : n₀ ≤ stageIdx m := hstage_ge hmn₀
        have h1_lt : 1 / ((stageIdx m : ℝ) + 1) < ε :=
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hn_le 1)).trans_lt hn₀
        have hσ_eq : σ m = Classical.choose (hex_tail m hm0) := by
          simp only [σ, hm0, ↓reduceDIte]
        have hbd := (Classical.choose_spec (hex_tail m hm0)).1
        rw [hσ_eq]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      exact (Filter.limsup_le_limsup hev_le).trans_eq (Filter.limsup_const _)
    by_cases htop : yLim = ⊤
    · have h1 := hy_bd 1 one_pos
      rw [htop] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top (L + 1)))
    by_cases hbot : yLim = ⊥
    · change yLim ≤ (L : EReal)
      rw [hbot]
      exact bot_le
    have hy_coe : (yLim.toReal : EReal) = yLim := EReal.coe_toReal htop hbot
    change yLim ≤ (L : EReal)
    rw [← hy_coe, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hy_bd ε hε
    rw [← hy_coe, EReal.coe_le_coe_iff] at h1
    exact h1

/-- Existence of a recovery sequence for the lifted discrete functional sequence
`renormalizedProfileEnergy`. -/
theorem renormalizedProfileEnergy_exists_recovery {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (r : TwistedStepProfile (2 * hStar) j) :
    ∃ u : ℕ → TwistedStepProfile (2 * hStar) j,
      Tendsto u atTop (𝓝 r) ∧
      limsup (fun m ↦ renormalizedProfileEnergy (N m) p J hStar (hN_mod m) (u m)) atTop ≤
        limitFunctional p J hStar j r := by
  obtain ⟨σ, hconv, hlimsup⟩ := gamma_recovery_spinSeq hp hJ hregime huniq hN_top hN_mod r
  let u : ℕ → TwistedStepProfile (2 * hStar) j := fun m ↦
    (phaseProfile hStar (σ m)).castTwist (hN_mod m)
  refine ⟨u, (tendsto_of_convergesToPhaseProfile hconv).1, ?_⟩
  refine (Filter.limsup_le_limsup (Eventually.of_forall fun m ↦ ?_)).trans hlimsup
  rw [renormalizedProfileEnergy_def]
  exact iInf_le_of_le (σ m) (iInf_le _ rfl)

end Papers.arxiv_2503_16230

end

