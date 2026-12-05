module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10388.UnitrackRay

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card

/-!
# Growth of Zeros of Horizontal Unitrack Iterates (Theorem D)

Formalization of Proposition `zeros` (**Theorem D**) in Section 4 of Ivan Molodyk,
*On the Complexity of Bicycle Unitracks* (`arXiv:2510.10388`): if the vertical coordinate `y_n` of
`γ_n = φ^n(γ_0)` has finitely many zeros on `[a, b]`, then `y_{n+1}` has strictly more zeros on
`[a, b]` (at least one additional zero), together with an unconditional non-vacuity witness on the
Finn/Wagon seed `finnExample`.

## Main declarations

* `HorizontalUnitrack.zeroSet`: the set `{t ∈ γ.domain | γ.y t = 0}` of horizontal-axis crossings.
* `exists_strictMono_zeros_unitrackMap`: if `γ.zeroSet` is finite of cardinality `m`, then
  `(unitrackMap γ).zeroSet` contains a strictly increasing sequence of `m + 1` zeros.
* `zeroSet_encard_ge_unitrackMap`: extended cardinality growth
  `γ.zeroSet.encard + 1 ≤ (unitrackMap γ).zeroSet.encard` without assuming finiteness of
  `(unitrackMap γ).zeroSet`.
* `zeroSet_ncard_lt_unitrackMap`: **Proposition `zeros` / Theorem D** — whenever `γ.zeroSet` and
  `(unitrackMap γ).zeroSet` are finite, `γ.zeroSet.ncard < (unitrackMap γ).zeroSet.ncard`.
* `zeroSet_ncard_unitrackIter_ge`: inductive lower bound
  `γ₀.zeroSet.ncard + n ≤ (γ_n).zeroSet.ncard` when the iterates `γ_0, …, γ_n` have finitely many
  zeros.
* `finnExample_zeroSet_eq`, `finnExample_zeroSet_finite`, `finnExample_zeroSet_ncard`,
  `unitrackMap_finnExample_zeroSet_finite`, `finnExample_zeroSet_ncard_lt_unitrackMap`,
  `unitrackMap_finnExample_zeroSet_ncard`: unconditional non-vacuity witness showing
  `finnExample.zeroSet.ncard = 2 < 3 = (unitrackMap finnExample).zeroSet.ncard`.

## Source correspondence

* Section 1, Theorem D & Section 4, Proposition `zeros`: `exists_strictMono_zeros_unitrackMap`,
  `zeroSet_encard_ge_unitrackMap`, `zeroSet_ncard_lt_unitrackMap`, `zeroSet_ncard_unitrackIter_ge`
* Section 1, Figure 1 (Finn/Wagon witness): `finnExample_zeroSet_eq`,
  `unitrackMap_finnExample_zeroSet_finite`, `finnExample_zeroSet_ncard_lt_unitrackMap`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_10388

/-! ### Zero set of a horizontal unitrack -/

/-- The set of parameters `t ∈ [γ.a, γ.b]` at which `γ` meets the horizontal axis (`y(t) = 0`). -/
def HorizontalUnitrack.zeroSet (γ : HorizontalUnitrack) : Set ℝ :=
  {t ∈ γ.domain | γ.y t = 0}

theorem HorizontalUnitrack.mem_zeroSet_iff (γ : HorizontalUnitrack) (t : ℝ) :
    t ∈ γ.zeroSet ↔ t ∈ γ.domain ∧ γ.y t = 0 :=
  Iff.rfl

theorem HorizontalUnitrack.a_mem_zeroSet (γ : HorizontalUnitrack) : γ.a ∈ γ.zeroSet :=
  ⟨γ.toCurve.a_mem_domain, γ.y_a⟩

theorem HorizontalUnitrack.b_mem_zeroSet (γ : HorizontalUnitrack) : γ.b ∈ γ.zeroSet :=
  ⟨γ.toCurve.b_mem_domain, γ.y_b⟩

theorem HorizontalUnitrack.two_le_zeroSet_ncard (γ : HorizontalUnitrack)
    (hfin : γ.zeroSet.Finite) : 2 ≤ γ.zeroSet.ncard := by
  have hsub : ({γ.a, γ.b} : Set ℝ) ⊆ γ.zeroSet := by
    intro t ht
    rcases ht with rfl | rfl
    · exact γ.a_mem_zeroSet
    · exact γ.b_mem_zeroSet
  have hcard : ({γ.a, γ.b} : Set ℝ).ncard = 2 :=
    Set.ncard_pair γ.hab.ne
  rw [← hcard]
  exact Set.ncard_le_ncard hsub hfin

theorem HorizontalUnitrack.not_isTrivial_of_zeroSet_finite (γ : HorizontalUnitrack)
    (hfin : γ.zeroSet.Finite) : ¬ γ.IsTrivial := by
  intro htriv
  have heq : γ.zeroSet = γ.domain := by
    ext t
    simp only [HorizontalUnitrack.mem_zeroSet_iff, and_iff_left_iff_imp]
    exact htriv t
  rw [heq] at hfin
  exact Set.Icc_infinite γ.hab hfin

/-! ### Integrating factor and Rolle's theorem for `y + y' / ‖γ'‖` -/

private noncomputable def integratingZeroFn (γ : HorizontalUnitrack) (t : ℝ) : ℝ :=
  γ.y t * Real.exp (γ.toCurve.arcLength t)

private theorem continuousOn_integratingZeroFn (γ : HorizontalUnitrack) :
    ContinuousOn (integratingZeroFn γ) γ.domain :=
  γ.toCurve.continuousOn_y.mul
    (Real.continuous_exp.comp_continuousOn γ.toCurve.continuousOn_arcLength)

private theorem hasDerivWithinAt_integratingZeroFn (γ : HorizontalUnitrack) {t : ℝ}
    (ht : t ∈ γ.domain) :
    HasDerivWithinAt (integratingZeroFn γ)
      (Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖ * (unitrackMap γ).y t)
      γ.domain t := by
  have hy : HasDerivWithinAt γ.toCurve.y (derivWithin γ.toCurve.y γ.domain t) γ.domain t :=
    (γ.toCurve.differentiableOn_y t ht).hasDerivWithinAt
  have hs : HasDerivWithinAt γ.toCurve.arcLength ‖γ.toCurve.vel t‖ γ.domain t :=
    γ.toCurve.hasDerivWithinAt_arcLength ht
  have hexp : HasDerivWithinAt (fun u ↦ Real.exp (γ.toCurve.arcLength u))
      (Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖) γ.domain t :=
    (Real.hasDerivAt_exp (γ.toCurve.arcLength t)).comp_hasDerivWithinAt t hs
  have hprod := hy.mul hexp
  have hvel_ne : ‖γ.toCurve.vel t‖ ≠ 0 := (γ.toCurve.norm_vel_pos ht).ne'
  have hderiv_eq :
      derivWithin γ.toCurve.y γ.domain t * Real.exp (γ.toCurve.arcLength t) +
        γ.toCurve.y t * (Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖) =
      Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖ * (unitrackMap γ).y t := by
    rw [unitrackMap_y, bicycleMap_y, ImmersedPlanarCurve.unitTangent_def, planeY_smul,
      ← γ.toCurve.derivWithin_y ht]
    have hcancel :
        Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖ *
          (‖γ.toCurve.vel t‖⁻¹ * derivWithin γ.toCurve.y γ.domain t) =
        derivWithin γ.toCurve.y γ.domain t * Real.exp (γ.toCurve.arcLength t) := by
      calc
        Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖ *
            (‖γ.toCurve.vel t‖⁻¹ * derivWithin γ.toCurve.y γ.domain t)
          = Real.exp (γ.toCurve.arcLength t) * (‖γ.toCurve.vel t‖ * ‖γ.toCurve.vel t‖⁻¹) *
              derivWithin γ.toCurve.y γ.domain t := by ring
        _ = derivWithin γ.toCurve.y γ.domain t * Real.exp (γ.toCurve.arcLength t) := by
            rw [mul_inv_cancel₀ hvel_ne, mul_one]; ring
    change derivWithin γ.toCurve.y γ.domain t * Real.exp (γ.toCurve.arcLength t) +
        γ.toCurve.y t * (Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖) =
      Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖ *
        (γ.toCurve.y t + ‖γ.toCurve.vel t‖⁻¹ * derivWithin γ.toCurve.y γ.domain t)
    linarith
  rw [← hderiv_eq]
  exact hprod

private theorem deriv_integratingZeroFn_eq_zero_iff (γ : HorizontalUnitrack) {t : ℝ}
    (ht : t ∈ Ioo γ.a γ.b) :
    deriv (integratingZeroFn γ) t = 0 ↔ (unitrackMap γ).y t = 0 := by
  have htd : t ∈ γ.domain := Ioo_subset_Icc_self ht
  have hd : HasDerivAt (integratingZeroFn γ)
      (Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖ * (unitrackMap γ).y t) t :=
    (hasDerivWithinAt_integratingZeroFn γ htd).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [hd.deriv]
  have hpos : 0 < Real.exp (γ.toCurve.arcLength t) * ‖γ.toCurve.vel t‖ :=
    mul_pos (Real.exp_pos _) (γ.toCurve.norm_vel_pos htd)
  exact mul_eq_zero.trans (or_iff_right hpos.ne')

/-! ### Proposition `zeros` (Theorem D) -/

/-- **Proposition `zeros` / Theorem D (injective witness)**: if `γ ∈ Y` has finitely many zeros
`m = γ.zeroSet.ncard` on `[γ.a, γ.b]`, then `φ(γ)` has at least `m + 1` strictly increasing zeros
on `[γ.a, γ.b]`. -/
theorem exists_strictMono_zeros_unitrackMap (γ : HorizontalUnitrack) (hfin : γ.zeroSet.Finite) :
    ∃ f : Fin (γ.zeroSet.ncard + 1) → ℝ,
      StrictMono f ∧ ∀ i, f i ∈ (unitrackMap γ).zeroSet := by
  classical
  let F : Finset ℝ := hfin.toFinset
  let l : List ℝ := F.sort (· ≤ ·)
  have hlen : l.length = γ.zeroSet.ncard := by
    rw [Finset.length_sort, Set.ncard_eq_toFinset_card γ.zeroSet hfin]
  have hsorted : l.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne ((F.pairwise_sort (· ≤ ·)).rel_get_of_lt hij)
        ((F.sort_nodup (· ≤ ·)).getElem_inj_iff.not.mpr hij.ne)
  have hmem_l : ∀ x : ℝ, x ∈ l ↔ x ∈ γ.zeroSet := fun x ↦ by
    simp [l, F, hfin.mem_toFinset]
  have h2le : 2 ≤ l.length := by
    rw [hlen]
    exact γ.two_le_zeroSet_ncard hfin
  have hstep : ∀ (i : ℕ) (hi : i + 1 < l.length),
      ∃ c ∈ Ioo l[i] l[i + 1], c ∈ (unitrackMap γ).zeroSet := by
    intro i hi
    have hlt : l[i] < l[i + 1] := hsorted.rel_get_of_lt (Nat.lt_succ_self i)
    have hmem1 : l[i] ∈ γ.zeroSet := (hmem_l _).mp (List.getElem_mem _)
    have hmem2 : l[i + 1] ∈ γ.zeroSet := (hmem_l _).mp (List.getElem_mem _)
    have hsub : Icc l[i] l[i + 1] ⊆ γ.domain := fun u hu ↦
      ⟨hmem1.1.1.trans hu.1, hu.2.trans hmem2.1.2⟩
    have hg_cont : ContinuousOn (integratingZeroFn γ) (Icc l[i] l[i + 1]) :=
      (continuousOn_integratingZeroFn γ).mono hsub
    have hg_eq : integratingZeroFn γ l[i] = integratingZeroFn γ l[i + 1] := by
      simp [integratingZeroFn, hmem1.2, hmem2.2]
    obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt hg_cont hg_eq
    have hc_dom : c ∈ Ioo γ.a γ.b :=
      ⟨lt_of_le_of_lt hmem1.1.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hmem2.1.2⟩
    have hcy : (unitrackMap γ).y c = 0 :=
      (deriv_integratingZeroFn_eq_zero_iff γ hc_dom).mp hc_deriv
    exact ⟨c, hc_mem, ⟨Ioo_subset_Icc_self hc_dom, hcy⟩⟩
  let c : ∀ i : Fin (l.length - 1), ℝ := fun i ↦
    Classical.choose (hstep i.1 (by omega))
  have hc_spec : ∀ i : Fin (l.length - 1),
      c i ∈ Ioo l[i.1] l[i.1 + 1] ∧ c i ∈ (unitrackMap γ).zeroSet := fun i ↦
    Classical.choose_spec (hstep i.1 (by omega))
  let g : Fin (l.length + 1) → ℝ := fun j ↦
    if hj0 : j.1 = 0 then γ.a
    else if hjl : j.1 = l.length then γ.b
    else c ⟨j.1 - 1, by omega⟩
  have hg_zero : ∀ j : Fin (l.length + 1), g j ∈ (unitrackMap γ).zeroSet := by
    intro j
    dsimp [g]
    split_ifs with hj0 hjl
    · exact (unitrackMap γ).a_mem_zeroSet
    · exact (unitrackMap γ).b_mem_zeroSet
    · exact (hc_spec ⟨j.1 - 1, by omega⟩).2
  have hl0_ge : γ.a ≤ l[0] := ((hmem_l _).mp (List.getElem_mem _)).1.1
  have hllast_le : l[l.length - 1] ≤ γ.b := ((hmem_l _).mp (List.getElem_mem _)).1.2
  have hg_mono : StrictMono g := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    dsimp [g]
    split_ifs <;> try omega
    · have hidx : j.1 + 1 - 1 = 0 := by omega
      have hlt1 := (hc_spec ⟨j.1 + 1 - 1, by omega⟩).1.1
      have heq0 : l[j.1 + 1 - 1] = l[0] := by congr 1
      linarith
    · have hidx : j.1 - 1 + 1 = l.length - 1 := by omega
      have hlt1 := (hc_spec ⟨j.1 - 1, by omega⟩).1.2
      have heq_l : l[j.1 - 1 + 1] = l[l.length - 1] := by congr 1
      linarith
    · have h1 := (hc_spec ⟨j.1 - 1, by omega⟩).1.2
      have h2 := (hc_spec ⟨j.1 + 1 - 1, by omega⟩).1.1
      have hidx : j.1 - 1 + 1 = j.1 + 1 - 1 := by omega
      have heq_l : l[j.1 - 1 + 1] = l[j.1 + 1 - 1] := by congr 1
      linarith
  let e : Fin (γ.zeroSet.ncard + 1) ≃o Fin (l.length + 1) :=
    Fin.castOrderIso (by omega)
  refine ⟨g ∘ e, hg_mono.comp e.strictMono, fun i ↦ hg_zero (e i)⟩

/-- **Proposition `zeros` (Theorem D)**: If `γ` and `φ(γ)` both have finitely many zeros on
`[γ.a, γ.b]`, then `φ(γ)` has strictly more zeros than `γ` (`ncard` increases by at least `1`). -/
theorem zeroSet_ncard_lt_unitrackMap (γ : HorizontalUnitrack)
    (hfin : γ.zeroSet.Finite) (hfin' : (unitrackMap γ).zeroSet.Finite) :
    γ.zeroSet.ncard < (unitrackMap γ).zeroSet.ncard := by
  obtain ⟨f, hmono, hmem⟩ := exists_strictMono_zeros_unitrackMap γ hfin
  have hsub : Set.range f ⊆ (unitrackMap γ).zeroSet := by
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hcard : (Set.range f).ncard = γ.zeroSet.ncard + 1 := by
    rw [Set.ncard_range_of_injective hmono.injective, Nat.card_fin]
  have hle := Set.ncard_le_ncard hsub hfin'
  omega

/-- Inductive zero-count growth for `γ_n = φ^n(γ_0)` when the first `n` iterates each have
finitely many zeros. -/
theorem zeroSet_ncard_unitrackIter_ge (γ₀ : HorizontalUnitrack) (n : ℕ)
    (hfin : ∀ k ≤ n, (unitrackIter γ₀ k).zeroSet.Finite) :
    γ₀.zeroSet.ncard + n ≤ (unitrackIter γ₀ n).zeroSet.ncard := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk ↦ hfin k (Nat.le_succ_of_le hk))
    have h2 := zeroSet_ncard_lt_unitrackMap (unitrackIter γ₀ n)
      (hfin n (Nat.le_succ n)) (by simpa [unitrackIter_succ] using hfin (n + 1) le_rfl)
    rw [unitrackIter_succ]
    omega

/-- Extended-cardinality version of Proposition `zeros` (**Theorem D**): if `γ.zeroSet` is
finite, then `(unitrackMap γ).zeroSet.encard` is at least `γ.zeroSet.encard + 1`, without assuming
finiteness of `(unitrackMap γ).zeroSet`. -/
theorem zeroSet_encard_ge_unitrackMap (γ : HorizontalUnitrack) (hfin : γ.zeroSet.Finite) :
    γ.zeroSet.encard + 1 ≤ (unitrackMap γ).zeroSet.encard := by
  obtain ⟨f, hmono, hmem⟩ := exists_strictMono_zeros_unitrackMap γ hfin
  have hsub : Set.range f ⊆ (unitrackMap γ).zeroSet := by
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hle : (Set.range f).encard ≤ (unitrackMap γ).zeroSet.encard :=
    Set.encard_le_encard hsub
  rw [hmono.injective.encard_range, ENat.card_eq_coe_natCard, Nat.card_fin] at hle
  rwa [← hfin.cast_ncard_eq, ← Nat.cast_one, ← Nat.cast_add]

/-! ### Unconditional non-vacuity witness (`finnExample`) -/

/-- Exact zero set of the Finn/Wagon seed `finnExample` on `[0, 1]`. -/
theorem finnExample_zeroSet_eq : finnExample.zeroSet = {0, 1} := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨ht_dom, hyt⟩
    change t ∈ Icc (0 : ℝ) 1 at ht_dom
    change finnFun t = 0 at hyt
    by_cases ht0 : t = 0
    · simp [ht0]
    · by_cases ht1 : t = 1
      · simp [ht1]
      · have hpos_arg : 0 < t * (1 - t) :=
          mul_pos (lt_of_le_of_ne ht_dom.1 (Ne.symm ht0))
            (sub_pos.mpr (lt_of_le_of_ne ht_dom.2 ht1))
        have hpos_f : 0 < finnFun t := by
          rw [finnFun_def]
          exact mul_pos (by norm_num) (expNegInvGlue.pos_of_pos hpos_arg)
        linarith
  · intro ht
    rcases ht with rfl | rfl
    · exact finnExample.a_mem_zeroSet
    · exact finnExample.b_mem_zeroSet

/-- `finnExample.zeroSet` is finite. -/
theorem finnExample_zeroSet_finite : finnExample.zeroSet.Finite := by
  rw [finnExample_zeroSet_eq]
  exact Set.toFinite _

/-- `finnExample` has exactly `2` zeros on `[0, 1]`. -/
theorem finnExample_zeroSet_ncard : finnExample.zeroSet.ncard = 2 := by
  rw [finnExample_zeroSet_eq]
  exact Set.ncard_pair (by norm_num)

private theorem hasDerivAt_finnFun_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt finnFun (finnFun t * ((1 - 2 * t) / (t * (1 - t)) ^ 2)) t := by
  have hu_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hu_deriv : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * t) t := by
    convert (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)) using 1
    simp only [Pi.sub_apply]
    ring
  have hinv : HasDerivAt (fun x : ℝ ↦ -(x * (1 - x))⁻¹)
      ((1 - 2 * t) / (t * (1 - t)) ^ 2) t := by
    convert (hu_deriv.inv hu_pos.ne').neg using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ ↦ 4 * Real.exp (-(x * (1 - x))⁻¹))
      (4 * Real.exp (-(t * (1 - t))⁻¹) * ((1 - 2 * t) / (t * (1 - t)) ^ 2)) t := by
    convert (hinv.exp.const_mul 4) using 1
    ring
  have heq : finnFun =ᶠ[𝓝 t] fun x : ℝ ↦ 4 * Real.exp (-(x * (1 - x))⁻¹) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [finnFun_eq_of_mem_Ioo hx, neg_div, one_div]
  have hd := hexp.congr_of_eventuallyEq heq
  rwa [← one_div, ← neg_div, ← finnFun_eq_of_mem_Ioo ht] at hd

private theorem unitrackMap_finnExample_y_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let d := finnFun t * ((1 - 2 * t) / (t * (1 - t)) ^ 2)
    (unitrackMap finnExample).y t = finnFun t + d / Real.sqrt (1 + d ^ 2) := by
  dsimp only
  set d : ℝ := finnFun t * ((1 - 2 * t) / (t * (1 - t)) ^ 2)
  have hd_finn : HasDerivAt finnFun d t := hasDerivAt_finnFun_of_mem_Ioo ht
  have hcomb : (fun u : ℝ ↦ planePt u (finnFun u)) =
      fun u : ℝ ↦ u • planePt 1 0 + finnFun u • planePt 0 1 := by
    funext u
    apply planePt_ext <;> simp
  have hpt : planePt 1 d = (1 : ℝ) • planePt 1 0 + d • planePt 0 1 := by
    apply planePt_ext <;> simp
  have htoFun : HasDerivAt finnExample.toCurve.toFun (planePt 1 d) t := by
    change HasDerivAt (fun u : ℝ ↦ planePt u (finnFun u)) (planePt 1 d) t
    rw [hcomb, hpt]
    exact ((hasDerivAt_id t).smul_const (planePt 1 0)).add (hd_finn.smul_const (planePt 0 1))
  have ht_dom : t ∈ finnExample.toCurve.domain := Ioo_subset_Icc_self ht
  have hvel : finnExample.toCurve.vel t = planePt 1 d :=
    htoFun.hasDerivWithinAt.derivWithin (finnExample.toCurve.uniqueDiffOn_domain t ht_dom)
  have hvel_norm : ‖finnExample.toCurve.vel t‖ = Real.sqrt (1 + d ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_planeX_sq_add_planeY_sq, hvel,
      planeX_planePt, planeY_planePt, one_pow]
  rw [unitrackMap_y, bicycleMap_y, ImmersedPlanarCurve.unitTangent_def, planeY_smul,
    hvel, planeY_planePt, ← hvel, hvel_norm, inv_mul_eq_div]
  rfl

private theorem finnFun_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < finnFun t := by
  rw [finnFun_eq_of_mem_Ioo ht]
  exact mul_pos (by norm_num) (Real.exp_pos _)

private theorem finnFun_lt_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : finnFun t < 1 := by
  have hu_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hu_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hdiv : 4 ≤ 1 / (t * (1 - t)) := by
    rw [le_div_iff₀ hu_pos]
    linarith
  have hexp_le : Real.exp (-1 / (t * (1 - t))) ≤ Real.exp (-4) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    linarith
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h4 : (4 : ℝ) = (4 : ℕ) * (1 : ℝ) := by norm_num
    rw [h4, Real.exp_nat_mul]
    calc
      (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
  have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, one_div]
    exact (inv_anti₀ (by norm_num) hexp4)
  rw [finnFun_eq_of_mem_Ioo ht]
  linarith

private theorem unitrackMap_finnExample_y_pos_of_mem_Ioc {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) : 0 < (unitrackMap finnExample).y t := by
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  rw [unitrackMap_finnExample_y_of_mem_Ioo ht01]
  have hf_pos : 0 < finnFun t := finnFun_pos_of_mem_Ioo ht01
  have hu_pos : 0 < (t * (1 - t)) ^ 2 := sq_pos_of_pos (mul_pos ht01.1 (sub_pos.mpr ht01.2))
  have hd_nonneg : 0 ≤ finnFun t * ((1 - 2 * t) / (t * (1 - t)) ^ 2) :=
    mul_nonneg hf_pos.le (div_nonneg (by linarith [ht.2]) hu_pos.le)
  have hsqrt_pos : 0 < Real.sqrt (1 + (finnFun t * ((1 - 2 * t) / (t * (1 - t)) ^ 2)) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith [div_nonneg hd_nonneg hsqrt_pos.le]

private noncomputable def finnZeroTestFn (t : ℝ) : ℝ :=
  ((2 * t - 1) / (t * (1 - t)) ^ 2) * Real.sqrt (1 - finnFun t ^ 2)

private theorem finnZeroTestFn_eq_one_of_mem {t : ℝ}
    (ht : t ∈ (unitrackMap finnExample).zeroSet ∩ Ioo (1 / 2) 1) :
    finnZeroTestFn t = 1 := by
  rcases ht with ⟨hzero, ht⟩
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hy0 : (unitrackMap finnExample).y t = 0 := hzero.2
  rw [unitrackMap_finnExample_y_of_mem_Ioo ht01] at hy0
  set f : ℝ := finnFun t
  set u : ℝ := t * (1 - t)
  set d : ℝ := f * ((1 - 2 * t) / u ^ 2)
  set r : ℝ := Real.sqrt (1 + d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hfr : f * r = -d := by
    have hmul := congrArg (· * r) hy0
    rw [zero_mul, add_mul, div_mul_cancel₀ d hr_pos.ne'] at hmul
    linarith
  have hsq : f ^ 2 * r ^ 2 = d ^ 2 := by
    calc
      f ^ 2 * r ^ 2 = (f * r) ^ 2 := by ring
      _ = (-d) ^ 2 := by rw [hfr]
      _ = d ^ 2 := by ring
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hf_pos : 0 < f := finnFun_pos_of_mem_Ioo ht01
  have hf_lt : f < 1 := finnFun_lt_one_of_mem_Ioo ht01
  have h1mf : 0 < 1 - f ^ 2 := by nlinarith
  have hd_sq : d ^ 2 = f ^ 2 * ((2 * t - 1) / u ^ 2) ^ 2 := by
    dsimp [d]
    ring
  have hrel : f ^ 2 * (((2 * t - 1) / u ^ 2) ^ 2 * (1 - f ^ 2)) = f ^ 2 * 1 := by
    nlinarith [hsq, hd_sq]
  have hprod_sq : ((2 * t - 1) / u ^ 2) ^ 2 * (1 - f ^ 2) = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hf_pos.ne') hrel
  have htest_sq : finnZeroTestFn t ^ 2 = 1 := by
    dsimp [finnZeroTestFn]
    change (((2 * t - 1) / u ^ 2) * Real.sqrt (1 - f ^ 2)) ^ 2 = 1
    rw [mul_pow, Real.sq_sqrt h1mf.le, hprod_sq]
  have hu_pos : 0 < u ^ 2 := sq_pos_of_pos (mul_pos ht01.1 (sub_pos.mpr ht01.2))
  have htest_nonneg : 0 ≤ finnZeroTestFn t :=
    mul_nonneg (div_nonneg (by linarith [ht.1]) hu_pos.le) (Real.sqrt_nonneg _)
  nlinarith

private theorem strictMonoOn_finnZeroTestFn :
    StrictMonoOn finnZeroTestFn (Ioo (1 / 2) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁' : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht₁.1], ht₁.2⟩
  have ht₂' : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht₂.1], ht₂.2⟩
  set u₁ : ℝ := t₁ * (1 - t₁)
  set u₂ : ℝ := t₂ * (1 - t₂)
  have hu₂_pos : 0 < u₂ := mul_pos ht₂'.1 (sub_pos.mpr ht₂'.2)
  have hu_lt : u₂ < u₁ := by
    have hdiff : u₁ - u₂ = (t₂ - t₁) * (t₁ + t₂ - 1) := by dsimp [u₁, u₂]; ring
    have hpos : 0 < (t₂ - t₁) * (t₁ + t₂ - 1) :=
      mul_pos (sub_pos.mpr hlt) (by linarith [ht₁.1, ht₂.1])
    linarith
  have hu₁_pos : 0 < u₁ := hu₂_pos.trans hu_lt
  have husq_lt : u₂ ^ 2 < u₁ ^ 2 := by nlinarith
  have husq_pos : 0 < u₂ ^ 2 := sq_pos_of_pos hu₂_pos
  have ha_pos : 0 < (2 * t₁ - 1) / u₁ ^ 2 :=
    div_pos (by linarith [ht₁.1]) (sq_pos_of_pos hu₁_pos)
  have ha_lt : (2 * t₁ - 1) / u₁ ^ 2 < (2 * t₂ - 1) / u₂ ^ 2 := by
    have h1 : (2 * t₁ - 1) / u₁ ^ 2 < (2 * t₂ - 1) / u₁ ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hu₁_pos)
    have h2 : (2 * t₂ - 1) / u₁ ^ 2 < (2 * t₂ - 1) / u₂ ^ 2 :=
      div_lt_div_of_pos_left (by linarith [ht₂.1]) husq_pos husq_lt
    exact h1.trans h2
  have hf₂_pos : 0 < finnFun t₂ := finnFun_pos_of_mem_Ioo ht₂'
  have hf₁_lt1 : finnFun t₁ < 1 := finnFun_lt_one_of_mem_Ioo ht₁'
  have hf_lt : finnFun t₂ < finnFun t₁ := by
    rw [finnFun_eq_of_mem_Ioo ht₂', finnFun_eq_of_mem_Ioo ht₁']
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
    have hinv : 1 / u₁ < 1 / u₂ := one_div_lt_one_div_of_lt hu₂_pos hu_lt
    rw [neg_div, neg_div]
    linarith
  have hrad_pos : 0 < Real.sqrt (1 - finnFun t₁ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [finnFun_pos_of_mem_Ioo ht₁'])
  have hrad_lt : Real.sqrt (1 - finnFun t₁ ^ 2) < Real.sqrt (1 - finnFun t₂ ^ 2) := by
    refine Real.sqrt_lt_sqrt (by nlinarith [finnFun_pos_of_mem_Ioo ht₁']) ?_
    nlinarith
  exact mul_lt_mul'' ha_lt hrad_lt ha_pos.le hrad_pos.le

private theorem unitrackMap_finnExample_zeroSet_inter_subsingleton :
    ((unitrackMap finnExample).zeroSet ∩ Ioo (1 / 2) 1).Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  refine strictMonoOn_finnZeroTestFn.injOn ht₁.2 ht₂.2 ?_
  rw [finnZeroTestFn_eq_one_of_mem ht₁, finnZeroTestFn_eq_one_of_mem ht₂]

private theorem unitrackMap_finnExample_zeroSet_subset :
    (unitrackMap finnExample).zeroSet ⊆
      {0, 1} ∪ ((unitrackMap finnExample).zeroSet ∩ Ioo (1 / 2) 1) := by
  intro t ht
  have ht_dom : t ∈ Icc (0 : ℝ) 1 := ht.1
  by_cases ht0 : t = 0
  · left; simp [ht0]
  · by_cases ht1 : t = 1
    · left; simp [ht1]
    · have ht_gt : 0 < t := lt_of_le_of_ne ht_dom.1 (Ne.symm ht0)
      have ht_lt : t < 1 := lt_of_le_of_ne ht_dom.2 ht1
      by_cases hhalf : t ≤ 1 / 2
      · exfalso
        have hpos := unitrackMap_finnExample_y_pos_of_mem_Ioc ⟨ht_gt, hhalf⟩
        linarith [ht.2]
      · right
        exact ⟨ht, not_le.mp hhalf, ht_lt⟩

/-- `(unitrackMap finnExample).zeroSet` is finite. -/
theorem unitrackMap_finnExample_zeroSet_finite : (unitrackMap finnExample).zeroSet.Finite :=
  ((Set.toFinite ({0, 1} : Set ℝ)).union
    unitrackMap_finnExample_zeroSet_inter_subsingleton.finite).subset
    unitrackMap_finnExample_zeroSet_subset

/-- Unconditional non-vacuity witness for **Proposition `zeros` (Theorem D)**:
`finnExample.zeroSet.ncard < (unitrackMap finnExample).zeroSet.ncard`. -/
theorem finnExample_zeroSet_ncard_lt_unitrackMap :
    finnExample.zeroSet.ncard < (unitrackMap finnExample).zeroSet.ncard :=
  zeroSet_ncard_lt_unitrackMap finnExample finnExample_zeroSet_finite
    unitrackMap_finnExample_zeroSet_finite

/-- `unitrackMap finnExample` has exactly `3` zeros on `[0, 1]`. -/
theorem unitrackMap_finnExample_zeroSet_ncard :
    (unitrackMap finnExample).zeroSet.ncard = 3 := by
  have hge : 3 ≤ (unitrackMap finnExample).zeroSet.ncard := by
    have hlt := finnExample_zeroSet_ncard_lt_unitrackMap
    rw [finnExample_zeroSet_ncard] at hlt
    omega
  have hfin_sup :
      (({0, 1} : Set ℝ) ∪ ((unitrackMap finnExample).zeroSet ∩ Ioo (1 / 2) 1)).Finite :=
    (Set.toFinite _).union unitrackMap_finnExample_zeroSet_inter_subsingleton.finite
  have hle1 : (unitrackMap finnExample).zeroSet.ncard ≤
      (({0, 1} : Set ℝ) ∪ ((unitrackMap finnExample).zeroSet ∩ Ioo (1 / 2) 1)).ncard :=
    Set.ncard_le_ncard unitrackMap_finnExample_zeroSet_subset hfin_sup
  have hle2 := Set.ncard_union_le ({0, 1} : Set ℝ)
    ((unitrackMap finnExample).zeroSet ∩ Ioo (1 / 2) 1)
  have hpair : ({0, 1} : Set ℝ).ncard = 2 := Set.ncard_pair (by norm_num)
  have hsub1 : ((unitrackMap finnExample).zeroSet ∩ Ioo (1 / 2) 1).ncard ≤ 1 :=
    (Set.ncard_le_one unitrackMap_finnExample_zeroSet_inter_subsingleton.finite).mpr
      fun a ha b hb ↦ unitrackMap_finnExample_zeroSet_inter_subsingleton ha hb
  omega

end Papers.arxiv_2510_10388
