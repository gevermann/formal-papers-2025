module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2502_17704.Examples
public import Papers.arxiv_2502_17704.FiniteComplexes
public import Papers.arxiv_2502_17704.FourIntervals

/-!
# Explicit Counterexamples for Source Discrepancies (`README.md#formalization-notes`)

Compiling `ℚ`-counterexamples witnessing every mathematical discrepancy in
`arXiv:2502.17704v1` (relative to its own proofs and definitions):

1. **`clm:lifted-boundary` boundary sign (`lifted_boundary_sign_counterexample`)**: over `ℚ`,
   `∂pz = w_final × f - w_init × s`, falsifying the paper's `w_init × s + w_final × f`.
2. **Appendix A `alg:lift-cycle` `w_init` sign (`alg_lift_cycle_wInit_sign_counterexample`)**:
   using `w_init = +∂z ∩ K[s, s]` (line 1360) fails to produce a relative cycle in `K̄(3, 5]`,
   whereas `w_init = -∂z ∩ K[s, s]` (line 603) succeeds.
3. **Section 6.4 `sec:extended-cc` lazy reduction sign (`extended_cc_lazy_sign_counterexample`)**:
   an `8`-cell `2`-dimensional zigzag `Δ`-complex over `ℚ` where `wLazy = -(1/2)τ + (1/2)σ` and
   `∂zLazy = -(1/2)τ + a - (1/2)σ`, so `(wLazy - ∂zLazy) τ = 0` while `(wLazy + ∂zLazy) τ = -1`.
4. **Section 2 open-open table direction (`open_open_table_direction_counterexample`)**:
   `K̄(b + 1, d)` and `K̄(b, d - 1)` fail to inject their relative boundary subcomplexes into
   `K̄(b, d)`, while `pz = v × [1, 3]` is a nontrivial apex representative in `H₁(K̄(1, 3))`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_17704

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

/-! ### 1. `clm:lifted-boundary` Sign Counterexample Over `ℚ` -/

section LiftedBoundarySign

/-- Over `ℚ`, on `singleVertexComplex` (`v : [1, 3]`) with `z = 0`, `wInit = v`, `s = 1`, `f = 3`,
the true boundary `∂pz` evaluates to `-1` on `v × 1`, falsifying `wInit × s + wFinal × f`
(`clm:lifted-boundary`, `arXiv:2502.17704v1` lines 646 and 1444). -/
theorem lifted_boundary_sign_counterexample :
    let K := singleVertexComplex
    let wInit : K.Chain ℚ 0 := Finsupp.single (ULift.up 0) 1
    let pz := liftCycle K ℚ 0 0 1 3 (fun _ ↦ 1) wInit
    let c₀ : PrismCell K 0 := PrismCell.vert (ULift.up 0) 1 (by decide) (by decide)
    prismBoundary K ℚ 0 pz c₀ = -1 ∧
      (vertLift K ℚ 1 0 wInit + vertLift K ℚ 3 0 (wInit +
        SemiSimplicialSet.boundary K.complex ℚ 0 (zRestrict K ℚ 0 (fun _ ↦ 1) 1 3))) c₀ = 1 := by
  let K := singleVertexComplex
  let wInit : K.Chain ℚ 0 := Finsupp.single (ULift.up 0) (1 : ℚ)
  let c₀ : PrismCell K 0 := PrismCell.vert (ULift.up 0) 1 (by decide) (by decide)
  have hbd : prismBoundary K ℚ 0 (liftCycleEasy K ℚ 0 0 1 3 (fun _ ↦ 1) wInit) =
      vertLift K ℚ 3 0 (liftCycleEasyFinalW K ℚ 0 0 1 3 (fun _ ↦ 1) wInit) -
        vertLift K ℚ 1 0 wInit := by
    refine prismBoundary_liftCycleEasy_of_le K ℚ (by decide) ?_ ?_ ?_ ?_ (zero_mem _) ?_
    · rw [(SemiSimplicialSet.chainComplex K.complex ℚ).shape 0 0 (by simp)]; rfl
    · rw [ZigzagDeltaComplex.intervalChains_level]
      exact Finsupp.single_mem_supported ℚ 1
        (by rw [ZigzagDeltaComplex.mem_intervalSubcomplex_iff]; decide)
    · intro τ hτ; simp at hτ
    · intro τ hτ; simp at hτ
    · intro σ _ hmax3; rw [singleVertexComplex_maxTime] at hmax3; omega
  have hstart : prismBoundary K ℚ 0 (liftCycle K ℚ 0 0 1 3 (fun _ ↦ 1) wInit) c₀ = -1 := by
    rw [← liftCycleEasy_eq_liftCycle,
      prismBoundary_liftCycleEasy_apply_vert_start K ℚ (by decide) hbd (ULift.up 0) _ _]
    simp [wInit]
  refine ⟨hstart, ?_⟩
  rw [Finsupp.add_apply, vertLift_apply_vert, vertLift_apply_vert]
  simp

end LiftedBoundarySign

/-! ### 2. `alg:lift-cycle` Line 1360 `wInit` Sign Counterexample Over `ℚ` -/

section AlgLiftCycleSign

/-- Two-vertex, one-edge zigzag complex `u:[1,9] → v:[3,9]` with edge `e:[5,7]` (`n = 10`). -/
@[reducible, expose] def liftSignComplex : ZigzagDeltaComplex.{0} :=
  mkOneDimZigzag.{0} ![0] ![1] 10 ![1, 3] ![9, 9] ![5] ![7]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma liftSignComplex_maxTime (v : liftSignComplex.Simplex 0) :
    liftSignComplex.maxTime v = 9 := by
  rcases v with ⟨v⟩; fin_cases v <;> rfl

/-- Taking `wInit = +∂z ∩ K[s, s]` (per Appendix A `alg:lift-cycle`, line 1360) for the relative
1-cycle `z = e` in `K(3, 5]` with `(s, f) = (3, 5)` fails `IsRelCycle` in `K̄(3, 5]`, whereas
`wInit = -∂z ∩ K[s, s]` (per Section 4 `alg:lift-cycle-reinterpreted`, line 603) succeeds. -/
theorem alg_lift_cycle_wInit_sign_counterexample :
    let K := liftSignComplex
    let z : K.Chain ℚ 1 := Finsupp.single (ULift.up 0) 1
    let t : K.Simplex 1 → ℤ := fun _ ↦ 5
    let wPos : K.Chain ℚ 0 := SemiSimplicialSet.boundary K.complex ℚ 0 z
    let wNeg : K.Chain ℚ 0 := - wPos
    K.IsBaseRelCycleOC ℚ 3 5 1 z ∧
      wPos ∈ (K.intervalChains ℚ 3 3).level 0 ∧
      ¬ ChainSubcomplex.IsRelCycle (prismInterlevel K ℚ (-1) 5)
        (prismInterlevel K ℚ (-1) 3) 1 (liftCycle K ℚ 0 z 3 5 t wPos) ∧
      ChainSubcomplex.IsRelCycle (prismInterlevel K ℚ (-1) 5)
        (prismInterlevel K ℚ (-1) 3) 1 (liftCycle K ℚ 0 z 3 5 t wNeg) := by
  let K := liftSignComplex
  let z : K.Chain ℚ 1 := Finsupp.single (ULift.up 0) (1 : ℚ)
  let t : K.Simplex 1 → ℤ := fun _ ↦ 5
  let wPos : K.Chain ℚ 0 := SemiSimplicialSet.boundary K.complex ℚ 0 z
  let wNeg : K.Chain ℚ 0 := - wPos
  have hdz : wPos = Finsupp.single (ULift.up 1) (1 : ℚ) - Finsupp.single (ULift.up 0) 1 := by
    dsimp only [wPos, z]
    exact boundary_oneDim_edge.{0, 0} (F := ℚ) ![0] ![1] 0
  have hz_mem : z ∈ (K.sublevelChains ℚ 5).level 1 := by
    rw [ZigzagDeltaComplex.sublevelChains_level]
    exact Finsupp.single_mem_supported ℚ 1 (by rw [ZigzagDeltaComplex.mem_sublevel_iff]; decide)
  have hwPos_sub : wPos ∈ (K.sublevelChains ℚ 3).level 0 := by
    rw [ZigzagDeltaComplex.sublevelChains_level, hdz]
    exact sub_mem
      (Finsupp.single_mem_supported ℚ 1 (by rw [ZigzagDeltaComplex.mem_sublevel_iff]; decide))
      (Finsupp.single_mem_supported ℚ 1 (by rw [ZigzagDeltaComplex.mem_sublevel_iff]; decide))
  have hz_oc : K.IsBaseRelCycleOC ℚ 3 5 1 z := by
    rw [ZigzagDeltaComplex.isBaseRelCycleOC_iff, ChainSubcomplex.isRelCycle_iff_succ,
      SemiSimplicialSet.chainComplex_d]
    exact ⟨hz_mem, hwPos_sub⟩
  have hwPos_int : wPos ∈ (K.intervalChains ℚ 3 3).level 0 := by
    rw [ZigzagDeltaComplex.intervalChains_level, hdz]
    exact sub_mem
      (Finsupp.single_mem_supported ℚ 1
        (by rw [ZigzagDeltaComplex.mem_intervalSubcomplex_iff]; decide))
      (Finsupp.single_mem_supported ℚ 1
        (by rw [ZigzagDeltaComplex.mem_intervalSubcomplex_iff]; decide))
  have hwNeg_int : wNeg ∈ (K.intervalChains ℚ 3 3).level 0 := neg_mem hwPos_int
  have hcyc0 : ∀ w : K.Chain ℚ 0,
      ((SemiSimplicialSet.chainComplex K.complex ℚ).d 0 (0 - 1)).hom w = 0 := fun w ↦ by
    rw [(SemiSimplicialSet.chainComplex K.complex ℚ).shape 0 0 (by simp)]; rfl
  have hz_sup : z ∈ (K.superlevelChains ℚ 3).level 1 := by
    rw [ZigzagDeltaComplex.superlevelChains_level]
    exact Finsupp.single_mem_supported ℚ 1 (by rw [ZigzagDeltaComplex.mem_superlevel_iff]; decide)
  have ht_alive : ∀ τ ∈ z.support, min 3 5 ≤ t τ ∧ t τ ≤ max 3 5 → K.aliveAt τ (t τ) := by
    rintro ⟨e⟩ _ _; fin_cases e; rw [ZigzagDeltaComplex.aliveAt_iff]; decide
  have ht_inter : ∀ τ ∈ z.support, min 3 5 ≤ K.maxTime τ → K.minTime τ ≤ max 3 5 →
      min 3 5 ≤ t τ ∧ t τ ≤ max 3 5 := fun _ _ _ _ ↦ ⟨by decide, by decide⟩
  have hbdry (w : K.Chain ℚ 0) : ∀ σ : K.Simplex 0, 3 ≤ K.maxTime σ → K.maxTime σ < 5 →
      (w + SemiSimplicialSet.boundary K.complex ℚ 0 z) σ = 0 := fun σ _ hlt ↦ by
    exfalso; rw [liftSignComplex_maxTime] at hlt; omega
  have hbdPos := prismBoundary_liftCycleEasy_of_le K ℚ (by decide : (3 : ℤ) ≤ 5) (hcyc0 wPos)
    hwPos_int ht_alive ht_inter hz_sup (hbdry wPos)
  have hbdNeg := prismBoundary_liftCycleEasy_of_le K ℚ (by decide : (3 : ℤ) ≤ 5) (hcyc0 wNeg)
    hwNeg_int ht_alive ht_inter hz_sup (hbdry wNeg)
  have hres : zRestrict K ℚ z t 3 5 = z := by
    refine zRestrict_eq_self K ℚ fun _ _ ↦ ⟨by decide, by decide⟩
  have hnot : ¬ ChainSubcomplex.IsRelCycle (prismInterlevel K ℚ (-1) 5)
      (prismInterlevel K ℚ (-1) 3) 1 (liftCycle K ℚ 0 z 3 5 t wPos) := by
    intro hrel
    rw [← liftCycleEasy_eq_liftCycle, ChainSubcomplex.isRelCycle_iff_succ, prismChainComplex_d]
      at hrel
    have hmem3 : prismBoundary K ℚ 0 (liftCycleEasy K ℚ 0 z 3 5 t wPos) ∈
        (prismInterlevel K ℚ (-1) 3).level 0 := hrel.2
    rw [prismInterlevel_level, Finsupp.mem_supported'] at hmem3
    let c₁ : PrismCell K 0 := PrismCell.vert (ULift.up 1) 5 (by decide) (by decide)
    have hc1_out : c₁ ∉ {c : PrismCell K 0 | (-1 : ℤ) ≤ c.timeMin ∧ c.timeMax ≤ 3} := by
      simp [c₁, PrismCell.timeMax_vert]
    have hzero := hmem3 c₁ hc1_out
    have hval : prismBoundary K ℚ 0 (liftCycleEasy K ℚ 0 z 3 5 t wPos) c₁ = 2 := by
      rw [prismBoundary_liftCycleEasy_apply_vert_finish K ℚ (by decide) hbdPos (ULift.up 1) _ _,
        liftCycleEasyFinalW_eq, hres]
      change (wPos + wPos) (ULift.up 1) = 2
      have h10 : (ULift.up 1 : liftSignComplex.Simplex 0) ≠ ULift.up 0 := by decide
      rw [hdz, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h10]
      norm_num
    rw [hval] at hzero
    norm_num at hzero
  have hgood : ChainSubcomplex.IsRelCycle (prismInterlevel K ℚ (-1) 5)
      (prismInterlevel K ℚ (-1) 3) 1 (liftCycle K ℚ 0 z 3 5 t wNeg) := by
    rw [← liftCycleEasy_eq_liftCycle, ChainSubcomplex.isRelCycle_iff_succ, prismChainComplex_d]
    refine ⟨?_, ?_⟩
    · have hmem := liftCycleEasy_mem_prismInterlevel K ℚ 0 z 3 5 t wNeg
      rw [min_eq_left (by decide), max_eq_right (by decide)] at hmem
      exact prismInterlevel_mono K ℚ (by decide) le_rfl 1 hmem
    · change prismBoundary K ℚ 0 (liftCycleEasy K ℚ 0 z 3 5 t wNeg) ∈ _
      rw [hbdNeg, liftCycleEasyFinalW_eq, hres]
      have hw0 : wNeg + SemiSimplicialSet.boundary K.complex ℚ 0 z = 0 := neg_add_cancel wPos
      rw [hw0, map_zero, zero_sub]
      refine neg_mem (vertLift_mem_prismInterlevel K ℚ (by decide) (by decide) 0 wNeg)
  exact ⟨hz_oc, hwPos_int, hnot, hgood⟩

end AlgLiftCycleSign

/-! ### 3. `sec:extended-cc` Lazy Reduction Sign Counterexample Over `ℚ` -/

section ExtendedCCLazySign

/-- Edge sources of the `8`-cell `2`-dimensional counterexample complex (`0 = v₀`, `1 = v₁`). -/
@[expose] def extCCSrc : Fin 4 → Fin 2 := ![0, 0, 0, 0]

/-- Edge targets (`τ, σ, a : v₀ → v₁`, `y : v₀ → v₀`). -/
@[expose] def extCCDst : Fin 4 → Fin 2 := ![1, 1, 1, 0]

/-- Triangle `0`-faces (`f₀(T₁) = τ`, `f₀(T₂) = a`). -/
@[expose] def extCCF0 : Fin 2 → Fin 4 := ![0, 2]

/-- Triangle `1`-faces (`f₁(T₁) = a`, `f₁(T₂) = σ`). -/
@[expose] def extCCF1 : Fin 2 → Fin 4 := ![2, 1]

/-- Triangle `2`-faces (`f₂(T₁) = y`, `f₂(T₂) = y`). -/
@[expose] def extCCF2 : Fin 2 → Fin 4 := ![3, 3]

/-- Eight-cell `2`-dimensional zigzag `Δ`-complex (`n = 42`) witnessing the `w_init - ∂z` vs
`w_init + ∂z` sign error in `arXiv:2502.17704v1` Section 6.4 (`line 1223`). -/
@[reducible, expose] def extCCErratumComplex : ZigzagDeltaComplex.{0} :=
  mkTwoDimZigzag.{0} extCCSrc extCCDst extCCF0 extCCF1 extCCF2
    (fun t ↦ by fin_cases t <;> rfl)
    (fun t ↦ by fin_cases t <;> rfl)
    (fun t ↦ by fin_cases t <;> rfl)
    42 ![1, 3] ![41, 39] ![5, 7, 9, 11] ![31, 27, 33, 29] ![13, 15] ![21, 19]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Cone filtration ordering for `extCCErratumComplex`. -/
@[expose] def extCCErratumOrder : ConeFiltrationOrder extCCErratumComplex 16 :=
  mkConeFiltrationOrder
    (fun i ↦ match i.1 with
      | 0 => ⟨0, .base (ULift.up 0)⟩
      | 1 => ⟨0, .base (ULift.up 1)⟩
      | 2 => ⟨1, .base (ULift.up 0)⟩
      | 3 => ⟨1, .base (ULift.up 1)⟩
      | 4 => ⟨1, .base (ULift.up 2)⟩
      | 5 => ⟨1, .base (ULift.up 3)⟩
      | 6 => ⟨2, .base (ULift.up 0)⟩
      | 7 => ⟨2, .base (ULift.up 1)⟩
      | 8 => ⟨1, .cone (ULift.up 0)⟩
      | 9 => ⟨1, .cone (ULift.up 1)⟩
      | 10 => ⟨2, .cone (ULift.up 2)⟩
      | 11 => ⟨2, .cone (ULift.up 0)⟩
      | 12 => ⟨2, .cone (ULift.up 3)⟩
      | 13 => ⟨2, .cone (ULift.up 1)⟩
      | 14 => ⟨3, .cone (ULift.up 0)⟩
      | _ => ⟨3, .cone (ULift.up 1)⟩)
    (fun
      | ⟨0, .base v⟩ => match v.down with | 0 => 0 | 1 => 1
      | ⟨1, .base e⟩ => match e.down with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5
      | ⟨2, .base t⟩ => match t.down with | 0 => 6 | 1 => 7
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone v⟩ => match v.down with | 0 => 8 | 1 => 9
      | ⟨2, .cone e⟩ => match e.down with | 2 => 10 | 0 => 11 | 3 => 12 | 1 => 13
      | ⟨3, .cone t⟩ => match t.down with | 0 => 14 | 1 => 15
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    (fun i ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
    (fun
      | ⟨0, .base v⟩ => by rcases v with ⟨v⟩; fin_cases v <;> rfl
      | ⟨1, .base e⟩ => by rcases e with ⟨e⟩; fin_cases e <;> rfl
      | ⟨2, .base t⟩ => by rcases t with ⟨t⟩; fin_cases t <;> rfl
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone v⟩ => by rcases v with ⟨v⟩; fin_cases v <;> rfl
      | ⟨2, .cone e⟩ => by rcases e with ⟨e⟩; fin_cases e <;> rfl
      | ⟨3, .cone t⟩ => by rcases t with ⟨t⟩; fin_cases t <;> rfl
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    ![false, false, false, false, false, false, false, false,
      true, true, true, true, true, true, true, true]
    ![1, 3, 5, 7, 9, 11, 13, 15, 0, 0, 0, 0, 0, 0, 0, 0]
    ![0, 0, 0, 0, 0, 0, 0, 0, 41, 39, 33, 31, 29, 27, 21, 19]
    (fun i ↦ by
      rcases i with ⟨i, hi⟩
      interval_cases i <;>
        first | exact ConeSimplex.isCone_base _ | exact ConeSimplex.isCone_cone _)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h <;> rfl)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h <;> rfl)
    (by decide) (by decide) (by decide)

/-- Rational encoding of expected cone boundary matrix `D` for `extCCErratumComplex`. -/
@[expose] def extCCD_q : Fin 16 → Fin 16 → ℤ × ℕ :=
  sparseColMatQ ![
    [], [], [(0, (-1, 0)), (1, (1, 0))], [(0, (-1, 0)), (1, (1, 0))],
    [(0, (-1, 0)), (1, (1, 0))], [],
    [(2, (1, 0)), (4, (-1, 0)), (5, (1, 0))], [(3, (-1, 0)), (4, (1, 0)), (5, (1, 0))],
    [(0, (1, 0))], [(1, (1, 0))],
    [(4, (1, 0)), (8, (1, 0)), (9, (-1, 0))], [(2, (1, 0)), (8, (1, 0)), (9, (-1, 0))],
    [(5, (1, 0))], [(3, (1, 0)), (8, (1, 0)), (9, (-1, 0))],
    [(6, (1, 0)), (10, (1, 0)), (11, (-1, 0)), (12, (-1, 0))],
    [(7, (1, 0)), (10, (-1, 0)), (12, (-1, 0)), (13, (1, 0))]]

/-- Rational encoding of expected reduced boundary matrix `R` for `extCCErratumComplex`. -/
@[expose] def extCCR_q : Fin 16 → Fin 16 → ℤ × ℕ :=
  sparseColMatQ ![
    [], [], [(0, (-1, 0)), (1, (1, 0))], [], [], [],
    [(2, (1, 0)), (4, (-1, 0)), (5, (1, 0))], [(2, (-1, 0)), (3, (-1, 0)), (4, (2, 0))],
    [(0, (1, 0))], [],
    [(4, (1, 0)), (8, (1, 0)), (9, (-1, 0))], [(2, (1, 1)), (3, (-1, 1))], [], [],
    [(6, (1, 0)), (10, (1, 0)), (11, (-1, 0)), (12, (-1, 0))],
    [(7, (1, 0)), (10, (-1, 0)), (12, (-1, 0)), (13, (1, 0))]]

/-- Rational encoding of expected column-operations matrix `V` for `extCCErratumComplex`. -/
@[expose] def extCCV_q : Fin 16 → Fin 16 → ℤ × ℕ :=
  sparseColMatQ ![
    [(0, (1, 0))], [(1, (1, 0))], [(2, (1, 0))], [(2, (-1, 0)), (3, (1, 0))],
    [(2, (-1, 0)), (4, (1, 0))], [(5, (1, 0))],
    [(6, (1, 0))], [(6, (-1, 0)), (7, (1, 0))], [(8, (1, 0))],
    [(2, (-1, 0)), (8, (-1, 0)), (9, (1, 0))], [(10, (1, 0))],
    [(6, (-1, 1)), (7, (1, 1)), (10, (-1, 0)), (11, (1, 0))],
    [(6, (-1, 0)), (10, (-1, 0)), (11, (1, 0)), (12, (1, 0))],
    [(6, (-1, 0)), (7, (1, 0)), (10, (-2, 0)), (11, (1, 0)), (13, (1, 0))],
    [(14, (1, 0))], [(15, (1, 0))]]

/-- Expected reduced boundary matrix `R` for `extCCErratumComplex` over `ℚ`. -/
@[expose] def extCCR_exp : Matrix (Fin 16) (Fin 16) ℚ := qMatToField extCCR_q

/-- Expected column-operations matrix `V` for `extCCErratumComplex` over `ℚ`. -/
@[expose] def extCCV_exp : Matrix (Fin 16) (Fin 16) ℚ := qMatToField extCCV_q

private lemma extCC_bd_edge (e : Fin 4) :
    SemiSimplicialSet.boundary extCCErratumComplex.complex ℚ 0
      (Finsupp.single (ULift.up e) 1) =
      Finsupp.single (ULift.up (extCCDst e)) (1 : ℚ) -
        Finsupp.single (ULift.up (extCCSrc e)) 1 :=
  boundary_twoDim_edge.{0, 0} extCCSrc extCCDst extCCF0 extCCF1 extCCF2
    (fun t ↦ by fin_cases t <;> rfl) (fun t ↦ by fin_cases t <;> rfl)
    (fun t ↦ by fin_cases t <;> rfl) e

private lemma extCC_bd_tri (t : Fin 2) :
    SemiSimplicialSet.boundary extCCErratumComplex.complex ℚ 1
      (Finsupp.single (ULift.up t) 1) =
      Finsupp.single (ULift.up (extCCF0 t)) (1 : ℚ) -
        Finsupp.single (ULift.up (extCCF1 t)) 1 +
        Finsupp.single (ULift.up (extCCF2 t)) 1 :=
  boundary_twoDim_tri.{0, 0} extCCSrc extCCDst extCCF0 extCCF1 extCCF2
    (fun t' ↦ by fin_cases t' <;> rfl) (fun t' ↦ by fin_cases t' <;> rfl)
    (fun t' ↦ by fin_cases t' <;> rfl) t

/-- Verification of `(coneR, coneV) = (extCCR_exp, extCCV_exp)` on `extCCErratumComplex`. -/
theorem extCCErratum_coneR_coneV_eq :
    coneR extCCErratumComplex ℚ extCCErratumOrder = extCCR_exp ∧
      coneV extCCErratumComplex ℚ extCCErratumOrder = extCCV_exp := by
  refine reduceMatrixPair_eq_of_coneMatQ_check extCCErratumOrder extCCD_q extCCR_q extCCV_q
    (fun j ↦ ?_) (by decide) (by decide)
  rcases j with ⟨j, hj⟩
  interval_cases j
  · exact coneBoundaryMatrix_twoDim_zero_q (j := 0) extCCErratumOrder extCCD_q rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_zero_q (j := 1) extCCErratumOrder extCCD_q rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 2) (iDst := 1) (iSrc := 0)
      extCCErratumOrder extCCD_q rfl rfl rfl (extCC_bd_edge 0) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 3) (iDst := 1) (iSrc := 0)
      extCCErratumOrder extCCD_q rfl rfl rfl (extCC_bd_edge 1) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 4) (iDst := 1) (iSrc := 0)
      extCCErratumOrder extCCD_q rfl rfl rfl (extCC_bd_edge 2) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 5) (iDst := 0) (iSrc := 0)
      extCCErratumOrder extCCD_q rfl rfl rfl (extCC_bd_edge 3) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_tri_q (j := 6) (i0 := 2) (i1 := 4) (i2 := 5)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl (extCC_bd_tri 0) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_tri_q (j := 7) (i0 := 4) (i1 := 3) (i2 := 5)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl (extCC_bd_tri 1) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 8) (iBase := 0)
      extCCErratumOrder extCCD_q rfl rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 9) (iBase := 1)
      extCCErratumOrder extCCD_q rfl rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 10) (iBase := 4) (iDst := 9) (iSrc := 8)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl (extCC_bd_edge 2) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 11) (iBase := 2) (iDst := 9) (iSrc := 8)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl (extCC_bd_edge 0) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 12) (iBase := 5) (iDst := 8) (iSrc := 8)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl (extCC_bd_edge 3) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 13) (iBase := 3) (iDst := 9) (iSrc := 8)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl (extCC_bd_edge 1) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_tri_q (j := 14) (iBase := 6)
      (i0 := 11) (i1 := 10) (i2 := 12)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl rfl (extCC_bd_tri 0) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_tri_q (j := 15) (iBase := 7)
      (i0 := 10) (i1 := 13) (i2 := 12)
      extCCErratumOrder extCCD_q rfl rfl rfl rfl rfl (extCC_bd_tri 1) (by decide)

/-- On `extCCErratumComplex`, the extended closed-closed pair `(σ, τ̂)` at `(3, 11)` has
`(wLazy - ∂zLazy) τ = 0`, falsifying `τ ∈ w_init - ∂z` (`arXiv:2502.17704v1` line 1223), whereas
`(wLazy + ∂zLazy) τ = -1 ≠ 0` (`extended_cc_lazy_structure`). -/
theorem extended_cc_lazy_sign_counterexample :
    let zLazy := coneBaseOut extCCErratumComplex ℚ 2
      (colToConeChain extCCErratumOrder
        ((coneV extCCErratumComplex ℚ extCCErratumOrder).col 11) 2)
    let wLazy := - coneBaseOut extCCErratumComplex ℚ 1
      (colToConeChain extCCErratumOrder
        ((coneR extCCErratumComplex ℚ extCCErratumOrder).col 11) 1)
    let τ : extCCErratumComplex.Simplex 1 := ULift.up 0
    (wLazy - SemiSimplicialSet.boundary extCCErratumComplex.complex ℚ 1 zLazy) τ = 0 ∧
      (wLazy + SemiSimplicialSet.boundary extCCErratumComplex.complex ℚ 1 zLazy) τ = -1 := by
  have hp :
      AlgebraicTopology.lowPivot? ((coneR extCCErratumComplex ℚ extCCErratumOrder).col 11) =
        some 3 :=
    lowPivot_col_eq_some_of_execQ extCCErratum_coneR_coneV_eq.1 (by decide)
  set zLazy := coneBaseOut extCCErratumComplex ℚ 2
    (colToConeChain extCCErratumOrder
      ((coneV extCCErratumComplex ℚ extCCErratumOrder).col 11) 2)
  set wLazy := - coneBaseOut extCCErratumComplex ℚ 1
    (colToConeChain extCCErratumOrder
      ((coneR extCCErratumComplex ℚ extCCErratumOrder).col 11) 1)
  have hz_eq : zLazy = (-1 / 2 : ℚ) • Finsupp.single (ULift.up 0) 1 +
      (1 / 2 : ℚ) • Finsupp.single (ULift.up 1) 1 := by
    ext ⟨t⟩
    dsimp only [zLazy]
    rw [coneBaseOut_apply, colToConeChain_apply, Matrix.col_apply, extCCErratum_coneR_coneV_eq.2]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    have hi0 : extCCErratumOrder.equiv.symm ⟨2, .base (ULift.up 0)⟩ = 6 :=
      extCCErratumOrder.equiv.symm_apply_eq.mpr rfl
    have hi1 : extCCErratumOrder.equiv.symm ⟨2, .base (ULift.up 1)⟩ = 7 :=
      extCCErratumOrder.equiv.symm_apply_eq.mpr rfl
    fin_cases t
    · have h0 : extCCV_exp 6 11 = (-1 / 2 : ℚ) := by
        simpa [extCCV_exp, qToField_def] using
          qMatToField_apply_eq_of_qEq (F := ℚ) (i := 6) (j := 11) extCCV_q (-1, 1) (by decide)
      dsimp; rw [hi0, h0]; simp
    · have h1 : extCCV_exp 7 11 = (1 / 2 : ℚ) := by
        simpa [extCCV_exp, qToField_def] using
          qMatToField_apply_eq_of_qEq (F := ℚ) (i := 7) (j := 11) extCCV_q (1, 1) (by decide)
      dsimp; rw [hi1, h1]; simp
  have hw_eq : wLazy = (-1 / 2 : ℚ) • Finsupp.single (ULift.up 0) 1 +
      (1 / 2 : ℚ) • Finsupp.single (ULift.up 1) 1 := by
    ext ⟨e⟩
    dsimp only [wLazy]
    rw [Finsupp.neg_apply, coneBaseOut_apply, colToConeChain_apply, Matrix.col_apply,
      extCCErratum_coneR_coneV_eq.1]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    have hi0 : extCCErratumOrder.equiv.symm ⟨1, .base (ULift.up 0)⟩ = 2 :=
      extCCErratumOrder.equiv.symm_apply_eq.mpr rfl
    have hi1 : extCCErratumOrder.equiv.symm ⟨1, .base (ULift.up 1)⟩ = 3 :=
      extCCErratumOrder.equiv.symm_apply_eq.mpr rfl
    have hi2 : extCCErratumOrder.equiv.symm ⟨1, .base (ULift.up 2)⟩ = 4 :=
      extCCErratumOrder.equiv.symm_apply_eq.mpr rfl
    have hi3 : extCCErratumOrder.equiv.symm ⟨1, .base (ULift.up 3)⟩ = 5 :=
      extCCErratumOrder.equiv.symm_apply_eq.mpr rfl
    fin_cases e
    · have h0 : extCCR_exp 2 11 = (1 / 2 : ℚ) := by
        simpa [extCCR_exp, qToField_def] using
          qMatToField_apply_eq_of_qEq (F := ℚ) (i := 2) (j := 11) extCCR_q (1, 1) (by decide)
      dsimp; rw [hi0, h0]; simp; norm_num
    · have h1 : extCCR_exp 3 11 = (-1 / 2 : ℚ) := by
        simpa [extCCR_exp, qToField_def] using
          qMatToField_apply_eq_of_qEq (F := ℚ) (i := 3) (j := 11) extCCR_q (-1, 1) (by decide)
      dsimp; rw [hi1, h1]; simp; norm_num
    · have h2 : extCCR_exp 4 11 = (0 : ℚ) :=
        qMatToField_apply_eq_int (i := 4) (j := 11) extCCR_q 0 (by decide)
      dsimp; rw [hi2, h2]; simp
    · have h3 : extCCR_exp 5 11 = (0 : ℚ) :=
        qMatToField_apply_eq_int (i := 5) (j := 11) extCCR_q 0 (by decide)
      dsimp; rw [hi3, h3]; simp
  have h01 : (ULift.up 0 : extCCErratumComplex.Simplex 1) ≠ ULift.up 1 := by decide
  have h02 : (ULift.up 0 : extCCErratumComplex.Simplex 1) ≠ ULift.up 2 := by decide
  have h03 : (ULift.up 0 : extCCErratumComplex.Simplex 1) ≠ ULift.up 3 := by decide
  have hdz_apply :
      SemiSimplicialSet.boundary extCCErratumComplex.complex ℚ 1 zLazy (ULift.up 0) = -1 / 2 := by
    rw [hz_eq, map_add, map_smul, map_smul, extCC_bd_tri 0, extCC_bd_tri 1]
    norm_num [extCCF0, extCCF1, extCCF2, Finsupp.single_eq_of_ne h01,
      Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h03]
  have hw_apply : wLazy (ULift.up 0) = -1 / 2 := by
    rw [hw_eq, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01]
    norm_num
  constructor
  · rw [Finsupp.sub_apply, hw_apply, hdz_apply]; norm_num
  · rw [Finsupp.add_apply, hw_apply, hdz_apply]; norm_num

end ExtendedCCLazySign

/-! ### 4. Section 2 Open-Open Summary Table Direction Counterexample -/

section OpenOpenDirection

/-- On `singleVertexComplex` (`v : [1, 3]`, `(b, d) = (1, 3)`), the mis-oriented open-open pairs
`K̄(b + 1, d)` and `K̄(b, d - 1)` from the Section 2 summary table (`arXiv:2502.17704v1`
lines 411–415) do not embed their relative subcomplexes into `K̄(b, d)`, while `pz = v × [1, 3]`
is a true apex representative in `H₁(K̄(1, 3))`. -/
theorem open_open_table_direction_counterexample :
    let K := singleVertexComplex
    let pz : PrismChain K ℚ 1 := horizSegSingle K ℚ (ULift.up 0) 1 3
    ¬ (prismInterlevel K ℚ (-1) 2 ⊔ prismInterlevel K ℚ 3 5 ≤
        prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 3 5) ∧
      ¬ (prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 2 5 ≤
        prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 3 5) ∧
      IsApexRepOO K ℚ 1 3 1 pz := by
  let K := singleVertexComplex
  let c₂ : PrismCell K 0 := PrismCell.vert (ULift.up 0) 2 (by decide) (by decide)
  have hc₂_not_bot : Finsupp.single c₂ (1 : ℚ) ∉
      (prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 3 5).level 0 := by
    intro hmem
    rw [ChainSubcomplex.level_sup, prismInterlevel_level, prismInterlevel_level] at hmem
    rcases Submodule.mem_sup.1 hmem with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
    have h1 : x₁ c₂ = 0 := Finsupp.notMem_support_iff.1 fun h ↦ by
      have hm : (-1 : ℤ) ≤ c₂.timeMin ∧ c₂.timeMax ≤ 1 := hx₁ h
      rw [PrismCell.timeMax_vert] at hm; omega
    have h2 : x₂ c₂ = 0 := Finsupp.notMem_support_iff.1 fun h ↦ by
      have hm : (3 : ℤ) ≤ c₂.timeMin ∧ c₂.timeMax ≤ 5 := hx₂ h
      rw [PrismCell.timeMin_vert] at hm; omega
    have hval := congrArg (fun f ↦ f c₂) hsum
    rw [Finsupp.add_apply, h1, h2, add_zero, Finsupp.single_eq_same] at hval
    exact zero_ne_one hval
  have hnot1 : ¬ (prismInterlevel K ℚ (-1) 2 ⊔ prismInterlevel K ℚ 3 5 ≤
      prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 3 5) := fun hle ↦ hc₂_not_bot <| by
    refine hle 0 ?_
    rw [ChainSubcomplex.level_sup, prismInterlevel_level]
    exact Submodule.mem_sup_left <| Finsupp.single_mem_supported ℚ 1
      (by simp [c₂, PrismCell.timeMin_vert, PrismCell.timeMax_vert])
  have hnot2 : ¬ (prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 2 5 ≤
      prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 3 5) := fun hle ↦ hc₂_not_bot <| by
    refine hle 0 ?_
    rw [ChainSubcomplex.level_sup, prismInterlevel_level, prismInterlevel_level]
    exact Submodule.mem_sup_right <| Finsupp.single_mem_supported ℚ 1
      (by simp [c₂, PrismCell.timeMin_vert, PrismCell.timeMax_vert])
  let v : K.Simplex 0 := ULift.up 0
  let pz : PrismChain K ℚ 1 := horizSegSingle K ℚ v 1 3
  have hpz_eq : pz = horizStepSingle K ℚ v 1 + horizStepSingle K ℚ v 2 := by
    have hico : Finset.Ico (1 : ℤ) 3 = {1, 2} := by decide
    simp only [pz, horizSegSingle_def, show (1 : ℤ) ≤ 3 by decide, ite_true, hico,
      Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
  have hbd : prismBoundary K ℚ 0 pz = vertSingle K ℚ v 3 - vertSingle K ℚ v 1 := by
    rw [hpz_eq, map_add, prismBoundary_horizStepSingle_zero K ℚ v 1 (by decide) (by decide),
      prismBoundary_horizStepSingle_zero K ℚ v 2 (by decide) (by decide),
      show (1 : ℤ) + 1 = 2 by rfl, show (2 : ℤ) + 1 = 3 by rfl]
    abel
  have hrel : ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K ℚ (-1) 1 ⊔ prismInterlevel K ℚ 3 ((K.length : ℤ) + 1)) 1 pz := by
    rw [ChainSubcomplex.isRelCycle_iff_succ, ChainSubcomplex.level_top, ChainSubcomplex.level_sup,
      prismChainComplex_d]
    refine ⟨Submodule.mem_top, ?_⟩
    change prismBoundary K ℚ 0 pz ∈ _
    rw [hbd]
    refine sub_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
    · rw [prismInterlevel_level, vertSingle_of_aliveAt K ℚ v 3 (by decide) (by decide)]
      exact Finsupp.single_mem_supported ℚ 1
        (by simp [K, PrismCell.timeMin_vert, PrismCell.timeMax_vert])
    · rw [prismInterlevel_level, vertSingle_of_aliveAt K ℚ v 1 (by decide) (by decide)]
      exact Finsupp.single_mem_supported ℚ 1
        (by simp [PrismCell.timeMin_vert, PrismCell.timeMax_vert])
  have h1 : prismBoundary K ℚ 0 pz (PrismCell.vert v 1 (by decide) (by decide)) ≠ 0 := by
    rw [hbd, Finsupp.sub_apply, vertSingle_apply_vert, vertSingle_apply_vert]
    simp
  have h3 : prismBoundary K ℚ 0 pz (PrismCell.vert v 3 (by decide) (by decide)) ≠ 0 := by
    rw [hbd, Finsupp.sub_apply, vertSingle_apply_vert, vertSingle_apply_vert]
    simp
  exact ⟨hnot1, hnot2, apex_representatives_OO K ℚ (by decide) hrel rfl h1 rfl h3⟩

end OpenOpenDirection

end Papers.arxiv_2502_17704
