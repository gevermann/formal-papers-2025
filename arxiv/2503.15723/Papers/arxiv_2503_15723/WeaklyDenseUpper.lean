module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.Onion
public import Papers.arxiv_2503_15723.MMSEPoly
public import Mathlib.Data.EReal.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Weakly Dense Upper Bound and Possibility of Recovery (`arxiv-2503.15723`)

Formalizes the first-moment threshold asymptotic (`lem:1mm_wek`), the permutation overlap tail
bound (`[MNSSZ23, Lemma 4.4]`), and the recovery upper bound (`lem:ease`) for weakly dense
planted subgraphs:

1. **First-moment threshold (`lem:1mm_wek`, `real_appendix_iz.tex:37-40`)**: defines
   `firstMomentThresh n H = M_H^{-1 / |H|}`, establishes the exact non-asymptotic copy-count
   sandwich `(n / v)^v ≤ n.choose v ≤ M_H ≤ n^v` for all `1 ≤ v ≤ n`, and deduces
   `p_{1M}(H) / n^{-v(H)/|H|} → 1` whenever `H` is weakly dense.
2. **Transitive `S_n` bridge & `[MNSSZ23, Lemma 4.4]` (`appendix_iz.tex:328-330`)**: identifies
   `uniformOn (isoCopies J)` as the pushforward of the uniform measure on `Equiv.Perm (Fin n)`
   along `τ ↦ J.map τ.toEmbedding`, defines `minOverlapVertices J ℓ`, proves the elementary
   permutation subset-intersection tail bound, and deduces `prob_inter_isoCopies_eq_le`.
3. **Possibility of recovery (`lem:ease`, `appendix_iz.tex:209-218, 304-340`)**: proves both the
   uniform-in-`q` sequential upper bound `thm_lem_ease_seq` (covering both `2 * v(H) ≤ n` and
   `n < 2 * v(H)`) and the constant-`q` `limsup` bounds `lem_ease`, `lem_ease_real`,
   `lem_ease_of_eventually_le`, and `lem_ease_phiThresh`.

## Main declarations

- `Papers.«arxiv-2503.15723».firstMomentThresh`, `firstMomentThresh_tendsto_weaklyDense`
  (`lem:1mm_wek`)
- `Papers.«arxiv-2503.15723».uniformOn_isoCopies_real_eq_perm_ncard`, `minOverlapVertices`,
  `perm_inter_card_ge_prob_le_descFactorial`, `perm_inter_card_ge_prob_le`,
  `prob_inter_isoCopies_eq_le` (`[MNSSZ23, Lemma 4.4]`)
- `Papers.«arxiv-2503.15723».thm_lem_ease_seq`, `lem_ease`, `lem_ease_real`,
  `lem_ease_of_eventually_le`, `lem_ease_phiThresh` (`lem:ease`)

## Source correspondence

- `real_appendix_iz.tex:37-40` (`lem:1mm_wek`): `firstMomentThresh`,
  `firstMomentThresh_tendsto_weaklyDense`.
- `appendix_iz.tex:209-218`, `304-340` (`lem:ease`, `[MNSSZ23, Lemma 4.4]`):
  `prob_inter_isoCopies_eq_le`, `thm_lem_ease_seq`, `lem_ease`, `lem_ease_real`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. First-Moment Threshold and `lem:1mm_wek` -/

section FirstMomentThreshold

/-- First-moment threshold `p_{1M}(H) = M_H^{-1 / |H|}` of `H : SimpleGraph (Fin n)`
(`lem:1mm_wek`, `real_appendix_iz.tex:38-39`). -/
noncomputable def firstMomentThresh (n : ℕ) (H : SimpleGraph (Fin n)) : ℝ :=
  ((isoCopies H).ncard : ℝ) ^ (-(1 : ℝ) / (H.edgeSet.ncard : ℝ))

lemma firstMomentThresh_def (n : ℕ) (H : SimpleGraph (Fin n)) :
    firstMomentThresh n H =
      ((isoCopies H).ncard : ℝ) ^ (-(1 : ℝ) / (H.edgeSet.ncard : ℝ)) := rfl

private lemma iso_support_eq_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.support = e '' G.support := by
  ext y; simp only [SimpleGraph.mem_support, Set.mem_image]
  constructor
  · rintro ⟨w, hyw⟩
    exact ⟨e.symm y, ⟨e.symm w, e.map_rel_iff.mp (by simpa using hyw)⟩, e.apply_symm_apply y⟩
  · rintro ⟨x, ⟨w, hxw⟩, rfl⟩; exact ⟨e w, e.map_rel_iff.mpr hxw⟩

private lemma iso_support_ncard_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.support.ncard = H.support.ncard := by
  rw [iso_support_eq_image e, Set.ncard_image_of_injective _ e.injective]

private lemma perm_of_finset_embedding {n : ℕ} (W : Finset (Fin n)) (f : W ↪ Fin n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ a : W, τ a.1 = f a := by
  classical
  let T : Finset (Fin n) := Finset.univ.image f
  let e₁ : {x : Fin n // x ∈ W} ≃ {y : Fin n // y ∈ T} := Equiv.ofBijective
    (fun x ↦ ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hy; ⟨x, Subtype.ext hx⟩⟩
  have hTcard : T.card = W.card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_coe]
  have hcCompl : Fintype.card {x : Fin n // x ∉ W} = Fintype.card {y : Fin n // y ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe]; omega
  let τ : Equiv.Perm (Fin n) := ((Equiv.sumCompl (· ∈ W)).symm.trans
    (Equiv.sumCongr e₁ (Fintype.equivOfCardEq hcCompl))).trans (Equiv.sumCompl (· ∈ T))
  refine ⟨τ, fun a ↦ ?_⟩
  simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos a.2, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl]; rfl

/-- Lower copy-count bound `n.choose v(H) ≤ M_H` valid for all `H : SimpleGraph (Fin n)` by
surjection onto `v(H)`-element support sets. -/
lemma choose_support_le_ncard_isoCopies {n : ℕ} (H : SimpleGraph (Fin n)) :
    n.choose H.support.ncard ≤ (isoCopies H).ncard := by
  classical
  let hfin := Set.toFinite (isoCopies H); let hsuppFin := Set.toFinite H.support
  let W : Finset (Fin n) := hsuppFin.toFinset
  have hWcard : W.card = H.support.ncard := (Set.ncard_eq_toFinset_card H.support hsuppFin).symm
  have hsurj : Set.SurjOn (fun H' : SimpleGraph (Fin n) ↦ (Set.toFinite H'.support).toFinset)
      (hfin.toFinset : Set (SimpleGraph (Fin n)))
      ((Finset.univ : Finset (Fin n)).powersetCard H.support.ncard : Set (Finset (Fin n))) := by
    intro A hA; rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    let eA : W ≃ A := Finset.equivOfCardEq (hWcard.trans hA.2.symm)
    obtain ⟨τ, hτ⟩ :=
      perm_of_finset_embedding W (eA.toEmbedding.trans (Function.Embedding.subtype _))
    refine ⟨H.map τ.toEmbedding, (Set.Finite.mem_toFinset hfin).mpr
      ((mem_isoCopies_iff).mpr ⟨⟨τ, fun {a b} ↦ ?_⟩⟩), ?_⟩
    · simp only [Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, _, _, hab, ha, hb⟩ ↦ τ.injective ha ▸ τ.injective hb ▸ hab,
        fun hab ↦ ⟨τ.injective.ne (H.ne_of_adj hab), a, b, hab, rfl, rfl⟩⟩
    ext y; rw [Set.Finite.mem_toFinset _, SimpleGraph.support_map]
    simp only [Equiv.coe_toEmbedding, Set.mem_image, SimpleGraph.mem_support]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxW : x ∈ W := (Set.Finite.mem_toFinset hsuppFin).mpr hx
      rw [hτ ⟨x, hxW⟩]; exact (eA ⟨x, hxW⟩).2
    · intro hy; let a₀ : W := eA.symm ⟨y, hy⟩
      exact ⟨a₀.1, (Set.Finite.mem_toFinset hsuppFin).mp a₀.2,
        (hτ a₀).trans (congrArg Subtype.val (eA.apply_symm_apply ⟨y, hy⟩))⟩
  have hle := Finset.card_le_card_of_surjOn _ hsurj
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    ← Set.ncard_eq_toFinset_card _ hfin] at hle

/-- Upper copy-count bound `M_H ≤ n.descFactorial v(H)` valid for all `H : SimpleGraph (Fin n)`.
-/
lemma ncard_isoCopies_le_descFactorial {n : ℕ} (H : SimpleGraph (Fin n)) :
    (isoCopies H).ncard ≤ n.descFactorial H.support.ncard := by
  classical
  let hfin := Set.toFinite (isoCopies H); let hsuppFin := Set.toFinite H.support
  let W : Finset (Fin n) := hsuppFin.toFinset
  have hWcard : Fintype.card W = H.support.ncard := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card H.support hsuppFin]
  let chooseIso : ∀ H' : SimpleGraph (Fin n), H' ∈ isoCopies H → H ≃g H' :=
    fun H' hH' ↦ (mem_isoCopies_iff.mp hH').some
  let F : SimpleGraph (Fin n) → (W ↪ Fin n) := fun H' ↦ if h : H' ∈ isoCopies H then
      ⟨fun x ↦ chooseIso H' h x.1, fun _ _ hxy ↦ Subtype.ext ((chooseIso H' h).injective hxy)⟩
    else ⟨Subtype.val, Subtype.val_injective⟩
  have hF_apply : ∀ H' (h : H' ∈ isoCopies H) (x : W), F H' x = chooseIso H' h x.1 := fun H' h x ↦
    by dsimp only [F]; split_ifs; rfl
  have hle_dir : ∀ {A₁ A₂ : SimpleGraph (Fin n)} (h₁ : A₁ ∈ isoCopies H) (h₂ : A₂ ∈ isoCopies H),
      (∀ x : W, chooseIso A₁ h₁ x.1 = chooseIso A₂ h₂ x.1) → A₁ ≤ A₂ := by
    intro A₁ A₂ h₁ h₂ hEq u v huv
    let φ₁ := chooseIso A₁ h₁; let φ₂ := chooseIso A₂ h₂
    have hadj : H.Adj (φ₁.symm u) (φ₁.symm v) := φ₁.symm.map_rel_iff.mpr huv
    have huEq : φ₂ (φ₁.symm u) = u :=
      (hEq ⟨_, (Set.Finite.mem_toFinset hsuppFin).mpr ⟨_, hadj⟩⟩).symm.trans (φ₁.apply_symm_apply u)
    have hvEq : φ₂ (φ₁.symm v) = v :=
      (hEq ⟨_, (Set.Finite.mem_toFinset hsuppFin).mpr ⟨_, hadj.symm⟩⟩).symm.trans
        (φ₁.apply_symm_apply v)
    rw [← huEq, ← hvEq]; exact φ₂.map_rel_iff.mpr hadj
  have hinj : Set.InjOn F (hfin.toFinset : Set (SimpleGraph (Fin n))) := by
    intro H₁ h1 H₂ h2 heq
    have hm1 := (Set.Finite.mem_toFinset hfin).mp h1
    have hm2 := (Set.Finite.mem_toFinset hfin).mp h2
    have hpt : ∀ x : W, chooseIso H₁ hm1 x.1 = chooseIso H₂ hm2 x.1 := fun x ↦ by
      have h := DFunLike.congr_fun heq x; rwa [hF_apply H₁ hm1 x, hF_apply H₂ hm2 x] at h
    exact le_antisymm (hle_dir hm1 hm2 hpt) (hle_dir hm2 hm1 fun x ↦ (hpt x).symm)
  have hle := Finset.card_le_card_of_injOn F (fun _ _ ↦ Finset.mem_univ _) hinj
  rwa [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, hWcard,
    ← Set.ncard_eq_toFinset_card _ hfin] at hle

/-- Upper copy-count bound `M_H ≤ n ^ v(H)` valid for all `H : SimpleGraph (Fin n)`. -/
lemma ncard_isoCopies_le_pow {n : ℕ} (H : SimpleGraph (Fin n)) :
    (isoCopies H).ncard ≤ n ^ H.support.ncard :=
  (ncard_isoCopies_le_descFactorial H).trans (Nat.descFactorial_le_pow n _)

/-- Elementary binomial lower bound `(n / v)^v ≤ n.choose v` holding for all `1 ≤ v ≤ n`. -/
lemma div_pow_le_choose {n v : ℕ} (hv : 1 ≤ v) (hvn : v ≤ n) :
    ((n : ℝ) / (v : ℝ)) ^ v ≤ (n.choose v : ℝ) := by
  have hstep : ∀ i : ℕ, i ≤ v →
      ((n : ℝ) / (v : ℝ)) ^ i ≤ (n.descFactorial i : ℝ) / (v.descFactorial i : ℝ) := by
    intro i hi; induction i with
    | zero => simp
    | succ i ih =>
      have hiv : i < v := hi
      have hvi_pos : (0 : ℝ) < (v - i : ℕ) := by exact_mod_cast (by omega : 0 < v - i)
      have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv
      have hratio : (n : ℝ) / (v : ℝ) ≤ ((n - i : ℕ) : ℝ) / ((v - i : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hv_pos hvi_pos, Nat.cast_sub (lt_of_lt_of_le hiv hvn).le,
          Nat.cast_sub hiv.le]
        have : (v : ℝ) ≤ n := by exact_mod_cast hvn
        nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      rw [pow_succ', Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm]
      exact mul_le_mul hratio (ih (le_of_lt hiv)) (by positivity) (by positivity)
  have hfin := hstep v le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_pos v).ne')] at hfin
  exact hfin

lemma IsWeaklyDense.eventually_edgeSet_ncard_pos {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) : ∀ᶠ n in Filter.atTop, 0 < (H n).edgeSet.ncard := by
  filter_upwards [hH.eventually_two_le_support, hH.eventually_mul_log_le 1] with n hv hmul
  have hvpos : (0 : ℝ) < (H n).support.ncard := by exact_mod_cast (by omega : 0 < _)
  have hlogpos : 0 < Real.log ((H n).support.ncard : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < _))
  exact_mod_cast (by nlinarith : (0 : ℝ) < ((H n).edgeSet.ncard : ℝ))

lemma IsWeaklyDense.tendsto_edgeSet_ncard {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) :
    Filter.Tendsto (fun n ↦ ((H n).edgeSet.ncard : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro C
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C' : ℝ := max C 1 / (2 * Real.log 2)
  filter_upwards [hH.eventually_two_le_support, hH.eventually_mul_log_le C'] with n hv hmul
  have h2R : (2 : ℝ) ≤ (H n).support.ncard := by exact_mod_cast hv
  have hprod : 2 * Real.log 2 ≤ ((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ) :=
    mul_le_mul h2R (Real.log_le_log (by norm_num) h2R) hlog2.le (by positivity)
  have h2ne : 2 * Real.log 2 ≠ 0 := by positivity
  have hC1 : max C 1 ≤ C' * ((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ) := by
    calc max C 1 = C' * (2 * Real.log 2) := by dsimp only [C']; field_simp [h2ne]
      _ ≤ C' * (((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by dsimp only [C']; positivity)
      _ = C' * ((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ) := by ring
  exact (le_max_left C 1).trans (hC1.trans hmul)

/-- First-moment threshold asymptotic (`lem:1mm_wek`, `real_appendix_iz.tex:37-40`):
for any weakly dense `H = H_n`, `p_{1M}(H_n) / n^{-v(H_n)/|H_n|} → 1`. -/
theorem firstMomentThresh_tendsto_weaklyDense {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) :
    Filter.Tendsto
      (fun n ↦ firstMomentThresh n (H n) /
        (n : ℝ) ^ (-((H n).support.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)))
      Filter.atTop (nhds 1) := by
  have hexp_zero : Filter.Tendsto
      (fun n ↦ ((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ) /
        ((H n).edgeSet.ncard : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp ((isWeaklyDense_def H).mp hH)).congr'
      (Filter.Eventually.of_forall fun n ↦ by dsimp only [Function.comp_apply]; rw [inv_div])
  have hupper_tendsto : Filter.Tendsto
      (fun n ↦ Real.exp (((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ) /
        ((H n).edgeSet.ncard : ℝ))) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hexp_zero
  have heq_ratio : ∀ᶠ n in Filter.atTop,
      firstMomentThresh n (H n) /
        (n : ℝ) ^ (-((H n).support.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)) =
      (((n : ℝ) ^ (H n).support.ncard) / ((isoCopies (H n)).ncard : ℝ)) ^
        ((1 : ℝ) / ((H n).edgeSet.ncard : ℝ)) := by
    filter_upwards [hH.eventually_two_le_support] with n hv
    set v := (H n).support.ncard; set k := (H n).edgeSet.ncard; set M := (isoCopies (H n)).ncard
    have hvn : v ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (H n).support) (Set.toFinite _)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hM_pos : (0 : ℝ) < M := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (isoCopies_nonempty (H n))
    have hnv_pos : (0 : ℝ) < (n : ℝ) ^ v := pow_pos hn_pos v
    rw [firstMomentThresh_def, show -(1 : ℝ) / (k : ℝ) = -((1 : ℝ) / (k : ℝ)) by ring,
      show -(v : ℝ) / (k : ℝ) = (v : ℝ) * -((1 : ℝ) / (k : ℝ)) by ring,
      Real.rpow_mul hn_pos.le, Real.rpow_natCast, Real.rpow_neg hM_pos.le,
      Real.rpow_neg hnv_pos.le, Real.div_rpow hnv_pos.le hM_pos.le]
    field_simp
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_).congr'
    (heq_ratio.mono fun _ h ↦ h.symm)
  · filter_upwards [hH.eventually_two_le_support, hH.eventually_edgeSet_ncard_pos] with n _ _
    set M := (isoCopies (H n)).ncard
    have hM_pos : (0 : ℝ) < M := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (isoCopies_nonempty (H n))
    have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (H n).support.ncard := by
      exact_mod_cast ncard_isoCopies_le_pow (H n)
    exact Real.one_le_rpow ((one_le_div hM_pos).mpr hM_le) (by positivity)
  · filter_upwards [hH.eventually_two_le_support, hH.eventually_edgeSet_ncard_pos] with n hv _
    set v := (H n).support.ncard; set k := (H n).edgeSet.ncard; set M := (isoCopies (H n)).ncard
    have hvn : v ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (H n).support) (Set.toFinite _)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have hM_pos : (0 : ℝ) < M := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (isoCopies_nonempty (H n))
    have hnv_pos : (0 : ℝ) < (n : ℝ) ^ v := pow_pos hn_pos v
    have hM_ge : ((n : ℝ) / (v : ℝ)) ^ v ≤ (M : ℝ) :=
      (div_pow_le_choose (by omega : 1 ≤ v) hvn).trans
        (by exact_mod_cast choose_support_le_ncard_isoCopies (H n))
    have hratio_le : ((n : ℝ) ^ v) / (M : ℝ) ≤ (v : ℝ) ^ v := by
      have hdiv_pos : (0 : ℝ) < ((n : ℝ) / (v : ℝ)) ^ v := pow_pos (div_pos hn_pos hv_pos) v
      have h2 : ((n : ℝ) ^ v) / (((n : ℝ) / (v : ℝ)) ^ v) = (v : ℝ) ^ v := by
        rw [div_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ hnv_pos.ne']
      exact (div_le_div_of_nonneg_left hnv_pos.le hdiv_pos hM_ge).trans_eq h2
    have hpow_le := Real.rpow_le_rpow (div_nonneg hnv_pos.le hM_pos.le) hratio_le
      (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
    have hexp_eq : ((v : ℝ) ^ v) ^ ((1 : ℝ) / (k : ℝ)) =
        Real.exp ((v : ℝ) * Real.log (v : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (v : ℝ) v, ← Real.rpow_mul hv_pos.le, Real.rpow_def_of_pos hv_pos]
      congr 1; ring
    exact hpow_le.trans_eq hexp_eq

end FirstMomentThreshold

/-! ### 2. Transitive `S_n` Permutation Bridge and `[MNSSZ23, Lemma 4.4]` -/

section PermutationOverlapTail

private lemma uniformOn_isoCopies_apply {n : ℕ} (J : SimpleGraph (Fin n))
    (E : Set (SimpleGraph (Fin n))) :
    uniformOn (isoCopies J) E =
      ((isoCopies J ∩ E).ncard : ℝ≥0∞) / ((isoCopies J).ncard : ℝ≥0∞) := by
  classical
  have hfinJ := Set.toFinite (isoCopies J); have hfinE := Set.toFinite E
  have hfinJE : (isoCopies J ∩ E).Finite := hfinJ.inter_of_left E
  have hinter : (hfinJ.toFinset ∩ hfinE.toFinset).card = (isoCopies J ∩ E).ncard := by
    rw [(Set.Finite.toFinset_inter hfinJ hfinE (h := hfinJE)).symm,
      ← Set.ncard_eq_toFinset_card _ hfinJE]
  conv_lhs => rw [← Set.Finite.coe_toFinset hfinJ, ← Set.Finite.coe_toFinset hfinE]
  rw [ProbabilityTheory.uniformOn_apply_finset, hinter, ← Set.ncard_eq_toFinset_card _ hfinJ]

private theorem map_uniformOn_perm_isoCopies {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (J : SimpleGraph (Fin n)) :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        (fun τ : Equiv.Perm (Fin n) ↦ J.map τ.toEmbedding) =
      uniformOn (isoCopies J) := by
  classical
  let φ : Equiv.Perm (Fin n) → SimpleGraph (Fin n) := fun τ ↦ J.map τ.toEmbedding
  have hφ_meas : Measurable φ := fun s _ ↦ (Set.toFinite (φ ⁻¹' s)).measurableSet
  have hmem_φ : ∀ τ : Equiv.Perm (Fin n), φ τ ∈ isoCopies J := fun τ ↦
    (mem_isoCopies_iff).mpr ⟨⟨τ, fun {a b} ↦ by
      simp only [φ, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, _, _, hab, ha, hb⟩ ↦ τ.injective ha ▸ τ.injective hb ▸ hab,
        fun hab ↦ ⟨τ.injective.ne (J.ne_of_adj hab), a, b, hab, rfl, rfl⟩⟩⟩⟩
  have hsurj : ∀ J' ∈ isoCopies J, ∃ π : Equiv.Perm (Fin n), φ π = J' := fun J' hJ' ↦ by
    obtain ⟨iso⟩ := mem_isoCopies_iff.mp hJ'
    refine ⟨iso.toEquiv, by ext u v; simp only [φ, Equiv.coe_toEmbedding]; exact
      ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ iso.map_rel_iff.mpr hab,
       fun huv ↦ ⟨J'.ne_of_adj huv, iso.symm u, iso.symm v, iso.symm.map_rel_iff.mpr huv,
         iso.apply_symm_apply u, iso.apply_symm_apply v⟩⟩⟩
  let stab : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun τ ↦ φ τ = J)
  have hfib_card : ∀ J' ∈ isoCopies J,
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ φ τ = J')).card = stab.card := by
    intro J' hJ'; obtain ⟨π, rfl⟩ := hsurj J' hJ'
    have hcomp : ∀ τ : Equiv.Perm (Fin n), φ (π * τ) = (φ τ).map π.toEmbedding := by
      intro τ; ext u v; simp only [φ, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨hne, a, b, hab, ha, hb⟩ ↦
          ⟨hne, τ a, τ b, ⟨(τ.injective.ne (J.ne_of_adj hab)), a, b, hab, rfl, rfl⟩, ha, hb⟩,
        fun ⟨hne, _, _, ⟨_, a, b, hab, rfl, rfl⟩, hu, hv⟩ ↦ ⟨hne, a, b, hab, hu, hv⟩⟩
    refine Finset.card_bij (fun τ _ ↦ π⁻¹ * τ) (fun τ hτ ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) fun τ' hτ' ↦
      ⟨π * τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left π τ'⟩
    · rw [Finset.mem_filter] at hτ ⊢
      refine ⟨Finset.mem_univ _, SimpleGraph.map_injective π.toEmbedding ?_⟩
      rw [← hcomp (π⁻¹ * τ), mul_inv_cancel_left]; exact hτ.2
    · rw [hcomp, (Finset.mem_filter.mp hτ').2]
  let hfinIso := Set.toFinite (isoCopies J)
  have htot : Fintype.card (Equiv.Perm (Fin n)) = (isoCopies J).ncard * stab.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
      (t := hfinIso.toFinset) fun τ _ ↦ (Set.Finite.mem_toFinset hfinIso).mpr (hmem_φ τ)
    rwa [Finset.card_univ, Finset.sum_congr rfl fun J' hJ' ↦
      hfib_card J' ((Set.Finite.mem_toFinset hfinIso).mp hJ'), Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfinIso] at hpart
  have hstab_pos : 0 < stab.card := Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext u v; simp [φ]⟩⟩
  ext E hE
  rw [Measure.map_apply hφ_meas hE, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finite _ (Set.toFinite _)]
  have hpre_card : (φ ⁻¹' E).ncard = (isoCopies J ∩ E).ncard * stab.card := by
    let hfinIE := Set.toFinite (isoCopies J ∩ E)
    have hpre_eq : (Set.toFinite (φ ⁻¹' E)).toFinset =
        hfinIE.toFinset.biUnion (fun J' ↦ Finset.univ.filter (fun τ ↦ φ τ = J')) := by
      ext τ
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_biUnion, Set.mem_inter_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨φ τ, ⟨hmem_φ τ, h⟩, rfl⟩, fun ⟨J', hJ', hEq⟩ ↦ hEq ▸ hJ'.2⟩
    have hdisj : Set.PairwiseDisjoint (hfinIE.toFinset : Set (SimpleGraph (Fin n)))
        (fun J' ↦ Finset.univ.filter (fun τ ↦ φ τ = J')) := fun J₁ _ J₂ _ hne ↦
      Finset.disjoint_left.mpr fun τ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), hpre_eq, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun J' hJ' ↦ hfib_card J' ((Set.Finite.mem_toFinset hfinIE).mp hJ').1,
      Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfinIE]
  rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite (φ ⁻¹' E)), hpre_card, htot,
    Nat.cast_mul, Nat.cast_mul, uniformOn_isoCopies_apply]
  have hstab0 : (stab.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hstab_pos.ne'
  rw [ENNReal.mul_div_mul_right _ _ hstab0 (ENNReal.natCast_ne_top _)]

private lemma uniformOn_isoCopies_real_eq_perm {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (J : SimpleGraph (Fin n)) (E : Set (SimpleGraph (Fin n))) :
    (uniformOn (isoCopies J)).real E =
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
        {τ : Equiv.Perm (Fin n) | J.map τ.toEmbedding ∈ E} := by
  have hmeas : Measurable (fun τ : Equiv.Perm (Fin n) ↦ J.map τ.toEmbedding) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  rw [← map_uniformOn_perm_isoCopies J, measureReal_def,
    Measure.map_apply hmeas (Set.toFinite E).measurableSet, measureReal_def]; rfl

/-- The uniform-copy probability `(uniformOn (isoCopies J)).real E` equals the permutation-orbit
fraction `|{τ : Perm (Fin n) | τ J ∈ E}| / n!`. -/
lemma uniformOn_isoCopies_real_eq_perm_ncard {n : ℕ}
    (J : SimpleGraph (Fin n)) (E : Set (SimpleGraph (Fin n))) :
    (uniformOn (isoCopies J)).real E =
      ({τ : Equiv.Perm (Fin n) | J.map τ.toEmbedding ∈ E}.ncard : ℝ) / (n.factorial : ℝ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let S : Set (Equiv.Perm (Fin n)) := {τ | J.map τ.toEmbedding ∈ E}
  have hfin : S.Finite := Set.toFinite S
  rw [uniformOn_isoCopies_real_eq_perm, measureReal_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finite S hfin, ← Set.ncard_eq_toFinset_card S hfin, Fintype.card_perm,
    Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Minimum number of vertices `v_ℓ(J)` in a subgraph `S ≤ J` with `ℓ` edges
(`appendix_iz.tex:330`). -/
noncomputable def minOverlapVertices {n : ℕ} (J : SimpleGraph (Fin n)) (ℓ : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ S ≤ J, S.edgeSet.ncard = ℓ ∧ S.support.ncard = v}

lemma minOverlapVertices_def {n : ℕ} (J : SimpleGraph (Fin n)) (ℓ : ℕ) :
    minOverlapVertices J ℓ =
      sInf {v : ℕ | ∃ S ≤ J, S.edgeSet.ncard = ℓ ∧ S.support.ncard = v} := rfl

lemma exists_subgraph_minOverlapVertices {n : ℕ} {J : SimpleGraph (Fin n)} {ℓ : ℕ}
    (hℓ : ℓ ≤ J.edgeSet.ncard) :
    ∃ S ≤ J, S.edgeSet.ncard = ℓ ∧ S.support.ncard = minOverlapVertices J ℓ := by
  classical
  have hℓ' : ℓ ≤ (Set.toFinite J.edgeSet).toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  obtain ⟨E₀, hE₀sub, hE₀card⟩ := Finset.exists_subset_card_eq hℓ'
  have hE₀sub' : (E₀ : Set (Sym2 (Fin n))) ⊆ J.edgeSet := fun e he ↦
    (Set.Finite.mem_toFinset _).mp (hE₀sub he)
  let S := SimpleGraph.fromEdgeSet (E₀ : Set (Sym2 (Fin n)))
  have hSJ : S ≤ J := fun u v huv ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at huv; exact J.mem_edgeSet.mp (hE₀sub' huv.1)
  have hSedges : S.edgeSet = (E₀ : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he hdiag ↦
      J.not_isDiag_of_mem_edgeSet (hE₀sub' he) hdiag).sdiff_eq_left
  have hne : {v : ℕ | ∃ S ≤ J, S.edgeSet.ncard = ℓ ∧ S.support.ncard = v}.Nonempty :=
    ⟨S.support.ncard, S, hSJ, hSedges ▸ (Set.ncard_coe_finset E₀).trans hE₀card, rfl⟩
  exact Nat.sInf_mem hne

lemma minOverlapVertices_le {n : ℕ} {J S : SimpleGraph (Fin n)} (hSJ : S ≤ J) :
    minOverlapVertices J S.edgeSet.ncard ≤ S.support.ncard := by
  rw [minOverlapVertices_def]; exact Nat.sInf_le ⟨S, hSJ, rfl, rfl⟩

lemma minOverlapVertices_le_support {n : ℕ} {J : SimpleGraph (Fin n)} {ℓ : ℕ}
    (hℓ : ℓ ≤ J.edgeSet.ncard) : minOverlapVertices J ℓ ≤ J.support.ncard := by
  obtain ⟨S, hSJ, _, hSsupp⟩ := exists_subgraph_minOverlapVertices hℓ
  rw [← hSsupp]; exact Set.ncard_le_ncard (SimpleGraph.support_mono hSJ) (Set.toFinite _)

private noncomputable def permRestrictSubEquiv {n : ℕ} (W B : Finset (Fin n)) :
    {τ : Equiv.Perm (Fin n) // ∀ a ∈ W, τ a ∈ B} ≃
      (W ↪ B) × Equiv.Perm {x : Fin n // x ∉ W} := by
  classical
  let ext₀ : (W ↪ B) → Equiv.Perm (Fin n) := fun f ↦
    (perm_of_finset_embedding W (f.trans (Function.Embedding.subtype _))).choose
  have hext₀ : ∀ (f : W ↪ B) (a : W), ext₀ f a.1 = (f a).1 := fun f a ↦
    (perm_of_finset_embedding W (f.trans (Function.Embedding.subtype _))).choose_spec a
  let e1 : {τ : Equiv.Perm (Fin n) // ∀ a ∈ W, τ a ∈ B} ≃
      (W ↪ B) × {π : Equiv.Perm (Fin n) // ∀ a, ¬ (a ∉ W) → π a = a} :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        let f : W ↪ B := ⟨fun a ↦ ⟨τ a.1, hτ a.1 a.2⟩,
          fun _ _ h ↦ Subtype.ext (τ.injective (congrArg Subtype.val h))⟩
        ⟨f, ⟨(ext₀ f)⁻¹ * τ, fun a ha ↦ by
          have haW : a ∈ W := by push Not at ha; exact ha
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
          exact (hext₀ f ⟨a, haW⟩).symm⟩⟩
      invFun := fun ⟨f, ⟨π, hπ⟩⟩ ↦ ⟨ext₀ f * π, fun a ha ↦ by
        simp only [Equiv.Perm.mul_apply, hπ a (by push Not; exact ha), hext₀ f ⟨a, ha⟩]
        exact (f ⟨a, ha⟩).2⟩
      left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (mul_inv_cancel_left _ τ)
      right_inv := fun ⟨f, ⟨π, hπ⟩⟩ ↦ by
        have hf : (⟨fun a : W ↦ ⟨(ext₀ f * π) a.1, by
            simp only [Equiv.Perm.mul_apply, hπ a.1 (by push Not; exact a.2), hext₀ f a]
            exact (f a).2⟩, fun _ _ h ↦ Subtype.ext ((ext₀ f * π).injective
              (congrArg Subtype.val h))⟩ : W ↪ B) = f := by
          ext a; simp [Equiv.Perm.mul_apply, hπ a.1 (by push Not; exact a.2), hext₀ f a]
        exact Prod.ext hf (Subtype.ext (by dsimp only; rw [hf]; exact inv_mul_cancel_left _ π)) }
  exact e1.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin n ↦ x ∉ W)).symm)

/-- Exact elementary permutation subset-intersection tail bound (`[MNSSZ23, Lemma 4.4]`):
the fraction of permutations `τ` with `w₀ ≤ (A.image τ ∩ B).card` is at most
`(v.choose w₀) * (u.descFactorial w₀) / (n.descFactorial w₀)`. -/
theorem perm_inter_card_ge_prob_le_descFactorial {n : ℕ}
    (A B : Finset (Fin n)) {v u w₀ : ℕ}
    (hv : A.card = v) (hu : B.card = u) (hwu : w₀ ≤ u) :
    ({τ : Equiv.Perm (Fin n) | w₀ ≤ (A.image τ ∩ B).card}.ncard : ℝ) / (n.factorial : ℝ) ≤
      (v.choose w₀ : ℝ) * (u.descFactorial w₀ : ℝ) / (n.descFactorial w₀ : ℝ) := by
  classical
  let E : Set (Equiv.Perm (Fin n)) := {τ | w₀ ≤ (A.image τ ∩ B).card}
  have hfinE : E.Finite := Set.toFinite E
  have hsub_union : hfinE.toFinset ⊆ (A.powersetCard w₀).biUnion
      (fun W ↦ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ ∀ a ∈ W, τ a ∈ B)) := by
    intro τ hτ
    rw [Set.Finite.mem_toFinset] at hτ; change w₀ ≤ (A.image τ ∩ B).card at hτ
    have hfilt_card : w₀ ≤ (A.filter (fun a ↦ τ a ∈ B)).card := by
      have himg : (A.filter (fun a ↦ τ a ∈ B)).image τ = A.image τ ∩ B := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨a, ⟨ha, hB⟩, hax⟩ ↦ ⟨⟨a, ha, hax⟩, hax ▸ hB⟩,
          fun ⟨⟨a, ha, hax⟩, hB⟩ ↦ ⟨a, ⟨ha, hax.symm ▸ hB⟩, hax⟩⟩
      rwa [← himg, Finset.card_image_of_injective _ τ.injective] at hτ
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hfilt_card
    exact Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr
      ⟨hWsub.trans (Finset.filter_subset _ _), hWcard⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun a ha ↦ (Finset.mem_filter.mp (hWsub ha)).2⟩⟩
  have hfiber : ∀ W ∈ A.powersetCard w₀,
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ ∀ a ∈ W, τ a ∈ B)).card =
        u.descFactorial w₀ * (n - w₀).factorial := fun W hW ↦ by
    rw [← Fintype.card_subtype, Fintype.card_congr (permRestrictSubEquiv W B),
      Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hW).2, hu]
  have hcard_le : E.ncard ≤ v.choose w₀ * (u.descFactorial w₀ * (n - w₀).factorial) := by
    rw [Set.ncard_eq_toFinset_card E hfinE]
    refine (Finset.card_le_card hsub_union).trans ((Finset.card_biUnion_le).trans ?_)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, hv, smul_eq_mul]
  have hwn : w₀ ≤ n := hwu.trans (hu ▸ (Finset.card_le_univ B).trans_eq (Fintype.card_fin n))
  have hfac_n : (n.factorial : ℝ) = (n.descFactorial w₀ : ℝ) * ((n - w₀).factorial : ℝ) := by
    exact_mod_cast by
      rw [Nat.descFactorial_eq_div hwn, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
  have hcard_leR : (E.ncard : ℝ) ≤
      (v.choose w₀ : ℝ) * (u.descFactorial w₀ : ℝ) * ((n - w₀).factorial : ℝ) := by
    calc (E.ncard : ℝ) ≤ ((v.choose w₀ * (u.descFactorial w₀ * (n - w₀).factorial) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcard_le
      _ = (v.choose w₀ : ℝ) * (u.descFactorial w₀ : ℝ) * ((n - w₀).factorial : ℝ) := by
          push_cast; ring
  have hfac_pos : (0 : ℝ) < ((n - w₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - w₀)
  have hdesc_pos : (0 : ℝ) < (n.descFactorial w₀ : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hwn
  change (E.ncard : ℝ) / (n.factorial : ℝ) ≤ _
  rw [hfac_n, div_le_div_iff₀ (mul_pos hdesc_pos hfac_pos) hdesc_pos]; nlinarith

private lemma two_pow_descFactorial_ge_pow {n w₀ : ℕ} (h2w : 2 * w₀ ≤ n) :
    (n : ℝ) ^ w₀ ≤ (2 : ℝ) ^ w₀ * (n.descFactorial w₀ : ℝ) := by
  induction w₀ with
  | zero => simp
  | succ w₀ ih =>
    have hstep : (n : ℝ) ≤ 2 * ((n - w₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : w₀ ≤ n)]
      have : 2 * ((w₀ : ℝ) + 1) ≤ n := by exact_mod_cast h2w
      linarith
    rw [pow_succ', pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
    calc (n : ℝ) * (n : ℝ) ^ w₀
        ≤ (2 * ((n - w₀ : ℕ) : ℝ)) * ((2 : ℝ) ^ w₀ * (n.descFactorial w₀ : ℝ)) :=
          mul_le_mul hstep (ih (by omega)) (by positivity) (by positivity)
      _ = (2 : ℝ) * (2 : ℝ) ^ w₀ * (((n - w₀ : ℕ) : ℝ) * (n.descFactorial w₀ : ℝ)) := by ring

/-- Weakened exponential-in-`v` permutation subset-intersection tail bound (`[MNSSZ23, Lemma 4.4]`):
when `2 * w₀ ≤ n` (in particular whenever `2 * u ≤ n` or `2 * v ≤ n`), the fraction of
permutations with `|(τ A) ∩ B| ≥ w₀` is at most `(4 * max u v)^v * n^(-w₀)`. -/
theorem perm_inter_card_ge_prob_le {n : ℕ}
    (A B : Finset (Fin n)) {v u w₀ : ℕ}
    (hv : A.card = v) (hu : B.card = u) (hwv : w₀ ≤ v) (hwu : w₀ ≤ u) (h2w : 2 * w₀ ≤ n) :
    ({τ : Equiv.Perm (Fin n) | w₀ ≤ (A.image τ ∩ B).card}.ncard : ℝ) / (n.factorial : ℝ) ≤
      (4 * (max u v : ℝ)) ^ v * (n : ℝ) ^ (-(w₀ : ℝ)) := by
  have h1 := perm_inter_card_ge_prob_le_descFactorial A B hv hu hwu
  by_cases hn0 : n = 0
  · subst hn0
    have hw0 : w₀ = 0 := by omega
    have hu0 : u = 0 := by have := Finset.card_le_univ B; rw [hu, Fintype.card_fin] at this; omega
    have hv0 : v = 0 := by have := Finset.card_le_univ A; rw [hv, Fintype.card_fin] at this; omega
    subst hw0 hu0 hv0; simp
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hdesc_pos : (0 : ℝ) < (n.descFactorial w₀ : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : w₀ ≤ n)
    have hinv_le : ((n.descFactorial w₀ : ℝ))⁻¹ ≤ (2 : ℝ) ^ w₀ * (n : ℝ) ^ (-(w₀ : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ hdesc_pos (pow_pos hn_pos w₀), one_mul]
      exact two_pow_descFactorial_ge_pow h2w
    have hprod_bound : (2 : ℝ) ^ v * (u : ℝ) ^ w₀ * (2 : ℝ) ^ w₀ ≤
        (4 * (max u v : ℝ)) ^ v := by
      rcases Nat.eq_zero_or_pos v with rfl | _
      · have hw0 : w₀ = 0 := by omega
        subst hw0; simp
      · have hm1 : (1 : ℝ) ≤ (max u v : ℝ) := by exact_mod_cast (by omega : 1 ≤ max u v)
        have hu_le : (u : ℝ) ^ w₀ ≤ (max u v : ℝ) ^ v :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left u v) w₀).trans
            (pow_le_pow_right₀ hm1 hwv)
        calc (2 : ℝ) ^ v * (u : ℝ) ^ w₀ * (2 : ℝ) ^ w₀
            ≤ (2 : ℝ) ^ v * (max u v : ℝ) ^ v * (2 : ℝ) ^ v :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by positivity))
                (pow_le_pow_right₀ (by norm_num) hwv) (by positivity) (by positivity)
          _ = (4 * (max u v : ℝ)) ^ v := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring
    calc ({τ : Equiv.Perm (Fin n) | w₀ ≤ (A.image τ ∩ B).card}.ncard : ℝ) / (n.factorial : ℝ)
        ≤ (v.choose w₀ : ℝ) * (u.descFactorial w₀ : ℝ) * ((n.descFactorial w₀ : ℝ))⁻¹ := by
          simpa [div_eq_mul_inv] using h1
      _ ≤ ((2 : ℝ) ^ v * (u : ℝ) ^ w₀ * (2 : ℝ) ^ w₀) * (n : ℝ) ^ (-(w₀ : ℝ)) := by
          have hchoose : (v.choose w₀ : ℝ) ≤ (2 : ℝ) ^ v := by
            exact_mod_cast Nat.choose_le_two_pow v w₀
          have hdesc : (u.descFactorial w₀ : ℝ) ≤ (u : ℝ) ^ w₀ := by
            exact_mod_cast Nat.descFactorial_le_pow u w₀
          calc (v.choose w₀ : ℝ) * (u.descFactorial w₀ : ℝ) * ((n.descFactorial w₀ : ℝ))⁻¹
              ≤ (2 : ℝ) ^ v * (u : ℝ) ^ w₀ * ((2 : ℝ) ^ w₀ * (n : ℝ) ^ (-(w₀ : ℝ))) :=
                mul_le_mul (mul_le_mul hchoose hdesc (by positivity) (by positivity))
                  hinv_le (by positivity) (by positivity)
            _ = ((2 : ℝ) ^ v * (u : ℝ) ^ w₀ * (2 : ℝ) ^ w₀) * (n : ℝ) ^ (-(w₀ : ℝ)) := by ring
      _ ≤ (4 * (max u v : ℝ)) ^ v * (n : ℝ) ^ (-(w₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_bound (by positivity)

/-- Graph intersection overlap tail bound (`[MNSSZ23, Lemma 4.4]`, `appendix_iz.tex:328-330`):
for `2 * v(H') ≤ n`, `v(J) ≤ v(H')`, and `ℓ ≤ |J|`, a uniform copy `J'` of `J` in `K_n` satisfies
`|(J' ⊓ H')| = ℓ` with probability at most `(4 * v(H'))^{v(H')} * n^{-minOverlapVertices J ℓ}`. -/
theorem prob_inter_isoCopies_eq_le {n : ℕ} (H' J : SimpleGraph (Fin n)) {ℓ : ℕ}
    (h2u : 2 * H'.support.ncard ≤ n) (hvu : J.support.ncard ≤ H'.support.ncard)
    (hℓ : ℓ ≤ J.edgeSet.ncard) :
    (uniformOn (isoCopies J)).real {J' | (J' ⊓ H').edgeSet.ncard = ℓ} ≤
      (4 * (H'.support.ncard : ℝ)) ^ H'.support.ncard *
        (n : ℝ) ^ (-(minOverlapVertices J ℓ : ℝ)) := by
  classical
  let hAfin : J.support.Finite := Set.toFinite _
  let hBfin : H'.support.Finite := Set.toFinite _
  let A : Finset (Fin n) := hAfin.toFinset; let B : Finset (Fin n) := hBfin.toFinset
  let v := J.support.ncard; let u := H'.support.ncard; let w₀ := minOverlapVertices J ℓ
  have hwv : w₀ ≤ v := minOverlapVertices_le_support hℓ
  have hwu : w₀ ≤ u := hwv.trans hvu
  have hsub_perm : {τ : Equiv.Perm (Fin n) | (J.map τ.toEmbedding ⊓ H').edgeSet.ncard = ℓ} ⊆
      {τ : Equiv.Perm (Fin n) | w₀ ≤ (A.image τ ∩ B).card} := by
    intro τ hτ
    change (J.map τ.toEmbedding ⊓ H').edgeSet.ncard = ℓ at hτ
    let J' := J.map τ.toEmbedding
    let S₀ : SimpleGraph (Fin n) := (J' ⊓ H').comap τ.toEmbedding
    have hS₀J : S₀ ≤ J := fun a b hab ↦ by
      rcases (SimpleGraph.comap_adj.mp hab).1 with ⟨_, _, _, h1, ha, hb⟩
      exact τ.injective ha ▸ τ.injective hb ▸ h1
    have hiso : S₀ ≃g (J' ⊓ H') := ⟨τ, fun {a b} ↦ by simp [S₀]⟩
    have hw_le : w₀ ≤ (J' ⊓ H').support.ncard := by
      have hmin := minOverlapVertices_le hS₀J
      rwa [iso_edgeSet_ncard_eq hiso, hτ, iso_support_ncard_eq hiso] at hmin
    have hsupp_sub : (J' ⊓ H').support ⊆ ((A.image τ ∩ B : Finset (Fin n)) : Set (Fin n)) := by
      intro y hy
      have hy1 := SimpleGraph.support_mono inf_le_left hy
      rw [SimpleGraph.support_map] at hy1
      rcases hy1 with ⟨x, hx, rfl⟩
      rw [Finset.coe_inter, Finset.coe_image]
      exact ⟨Set.mem_image_of_mem _ ((Set.Finite.mem_toFinset hAfin).mpr hx),
        (Set.Finite.mem_toFinset hBfin).mpr (SimpleGraph.support_mono inf_le_right hy)⟩
    exact hw_le.trans
      (by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsupp_sub (Set.toFinite _))
  rw [uniformOn_isoCopies_real_eq_perm_ncard]
  have hmono : ({τ : Equiv.Perm (Fin n) | (J.map τ.toEmbedding ⊓ H').edgeSet.ncard = ℓ}.ncard :
        ℝ) / (n.factorial : ℝ) ≤
      ({τ : Equiv.Perm (Fin n) | w₀ ≤ (A.image τ ∩ B).card}.ncard : ℝ) / (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub_perm (Set.toFinite _))) (Nat.cast_nonneg _)
  have hbound := hmono.trans (perm_inter_card_ge_prob_le A B
    (Set.ncard_eq_toFinset_card _ hAfin).symm (Set.ncard_eq_toFinset_card _ hBfin).symm
    hwv hwu (by omega))
  have hmax : max (u : ℝ) (v : ℝ) = u := by exact_mod_cast max_eq_left hvu
  rw [hmax] at hbound
  have hpow_le : (4 * (u : ℝ)) ^ v ≤ (4 * (u : ℝ)) ^ u := by
    rcases Nat.eq_zero_or_pos v with hv0 | _
    · rw [hv0, pow_zero]
      rcases Nat.eq_zero_or_pos u with hu0 | _
      · simp [hu0]
      · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * u))
    · exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 4 * u)) hvu
  exact hbound.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))

end PermutationOverlapTail

/-! ### 3. Possibility of Recovery (`lem:ease`, `appendix_iz.tex:209-218, 304-340`) -/

section PossibilityOfRecovery

/-- Under `G(Fin n, p)`, the probability that `G₀` contains a fixed graph `K` is `p ^ |K|`. -/
lemma binomialRandom_real_le {n : ℕ} (p : unitInterval) (K : SimpleGraph (Fin n)) :
    (G(Fin n, p)).real {G₀ : SimpleGraph (Fin n) | K ≤ G₀} = (p : ℝ) ^ K.edgeSet.ncard := by
  classical
  let hKfin : K.edgeSet.Finite := Set.toFinite _
  let B : Finset (Sym2 (Fin n)) := hKfin.toFinset
  have hBu : (B : Set (Sym2 (Fin n))) ⊆ Sym2.diagSetᶜ := by
    rw [Set.Finite.coe_toFinset]; exact K.edgeSet_subset_compl_diagSet
  have himg : SimpleGraph.edgeSet '' {G₀ : SimpleGraph (Fin n) | K ≤ G₀} =
      {S ∈ {S : Set (Sym2 (Fin n)) | (B : Set (Sym2 (Fin n))) ⊆ S} | S ⊆ Sym2.diagSetᶜ} := by
    ext S
    simp only [Set.mem_image, Set.mem_ofPred_eq, B, Set.Finite.coe_toFinset]
    constructor
    · rintro ⟨G₀, hKG, rfl⟩
      exact ⟨SimpleGraph.edgeSet_mono hKG, G₀.edgeSet_subset_compl_diagSet⟩
    · rintro ⟨hKS, hSdiag⟩
      have hdisj : (S \ Sym2.diagSet) = S :=
        (Set.subset_compl_iff_disjoint_right.mp hSdiag).sdiff_eq_left
      refine ⟨SimpleGraph.fromEdgeSet S, ?_, ?_⟩
      · rw [← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_fromEdgeSet, hdisj]
        exact hKS
      · rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj]
  rw [measureReal_def, SimpleGraph.binomialRandom_apply', himg,
    ← setBernoulli_apply_eq_apply_subsets (Sym2.diagSetᶜ) p {S | (B : Set (Sym2 (Fin n))) ⊆ S},
    ← measureReal_def, setBernoulli_real_subset_finset p hBu,
    ← Set.ncard_eq_toFinset_card _ hKfin]

private lemma exists_rhoTildeThresh_maximizer {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ J : SimpleGraph (Fin n), J ≤ H ∧ q * (H.edgeSet.ncard : ℝ) < (J.edgeSet.ncard : ℝ) ∧
      0 < rhoTildeThresh H q ∧
      ∀ S ≤ J, (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) →
        rhoTildeThresh H q ≤ rhoCut J S := by
  classical
  let f : SimpleGraph (Fin n) → ℝ≥0∞ := fun J ↦
    ⨅ (S : SimpleGraph (Fin n)) (_ : S ≤ J)
      (_ : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)), rhoCut J S
  obtain ⟨J, hJmem, hJmax⟩ := (Finset.univ.filter (· ≤ H)).exists_max_image f
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hJH : J ≤ H := (Finset.mem_filter.mp hJmem).2
  have hrho_eq : rhoTildeThresh H q = f J := by
    rw [rhoTildeThresh_def]
    exact le_antisymm
      (iSup₂_le fun J' hJ' ↦ hJmax J' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩))
      (le_iSup₂_of_le J hJH le_rfl)
  have hfH_pos : 0 < f H := by
    let candS := Finset.univ.filter fun S : SimpleGraph (Fin n) ↦
      S ≤ H ∧ (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)
    obtain ⟨S₀, hS₀mem, hS₀min⟩ := candS.exists_min_image (rhoCut H)
      ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, by
        simp [mul_nonneg hq0 (Nat.cast_nonneg _)]⟩⟩
    have hS₀ := (Finset.mem_filter.mp hS₀mem).2
    have hS₀lt : S₀ < H := lt_of_le_of_ne hS₀.1 fun hEq ↦ by
      rw [hEq] at hS₀; have : (0 : ℝ) < H.edgeSet.ncard := (by exact_mod_cast hH); nlinarith
    have hfH_eq : f H = rhoCut H S₀ := le_antisymm ((iInf₂_le S₀ hS₀.1).trans (iInf_le _ hS₀.2))
      (le_iInf₂ fun S hSH ↦ le_iInf fun hSc ↦
        hS₀min S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSH, hSc⟩))
    rw [hfH_eq]; exact rhoCut_pos_of_lt hS₀lt
  have hfJ_pos : 0 < f J := lt_of_lt_of_le hfH_pos
    (hJmax H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
  have hJgt : q * (H.edgeSet.ncard : ℝ) < (J.edgeSet.ncard : ℝ) := by
    by_contra hle; push Not at hle
    have hf0 : f J ≤ 0 := ((iInf_le _ J).trans (iInf_le _ (le_rfl : J ≤ J))).trans
      ((iInf_le _ hle).trans_eq (rhoCut_self J))
    exact absurd (lt_of_lt_of_le hfJ_pos hf0) (lt_irrefl 0)
  exact ⟨J, hJH, hJgt, hrho_eq ▸ hfJ_pos, fun S hSJ hScard ↦
    hrho_eq ▸ (iInf₂_le S hSJ).trans (iInf_le _ hScard)⟩

/-- Positivity of `phiTildeThresh n H q` whenever `H` has at least one edge and `q ∈ [0, 1)`. -/
lemma phiTildeThresh_pos {n : ℕ} {H : SimpleGraph (Fin n)} (hH : 0 < H.edgeSet.ncard)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < phiTildeThresh n H q := by
  obtain ⟨_, _, _, hrho_pos, _⟩ := exists_rhoTildeThresh_maximizer hH hq0 hq1
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : H = ⊥ := Subsingleton.elim _ _; subst this; exact absurd hH (by simp)
    · exact hn
  rw [phiTildeThresh_of_lt_one H hq1, edgeThresh_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hrho_pos.ne']
  exact Real.rpow_pos_of_pos (by exact_mod_cast hn_pos) _

private lemma plantedSubgraphMMSE_le_add_prob_small_overlap {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {q δ : ℝ} (hq1 : q < 1) (hδ : 0 < δ) (p : unitInterval) :
    plantedSubgraphMMSE n H p ≤
      1 - q + δ + (plantedSubgraphJoint n H p).real
        {ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
          ∃ H' ∈ isoCopies H, H' ≤ ω.2 ∧
            ((ω.1 ⊓ H').edgeSet.ncard : ℝ) ≤ (q - δ) * (H.edgeSet.ncard : ℝ)} := by
  classical
  let _ := isProbabilityMeasure_uniformOn_isoCopies H
  set μ := plantedSubgraphJoint n H p
  let E : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    {ω | ∃ H' ∈ isoCopies H, H' ≤ ω.2 ∧
      ((ω.1 ⊓ H').edgeSet.ncard : ℝ) ≤ (q - δ) * (H.edgeSet.ncard : ℝ)}
  let F : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    {ω | ω.1 ∈ isoCopies H ∧ ω.1 ≤ ω.2}
  have hF_ae : ∀ᵐ ω ∂μ, ω ∈ F := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    have hsing : ∀ ω ∈ Fᶜ, μ {ω} = 0 := fun ω hω ↦ by
      rw [← measureReal_eq_zero_iff (measure_ne_top μ {ω}), plantedSubgraphJoint_real_singleton,
        ite_eq_right_iff]
      exact fun hF ↦ absurd hF hω
    have hFc : Fᶜ = ⋃ ω ∈ (Set.toFinite Fᶜ).toFinset, ({ω} : Set _) := by ext ω; simp
    calc μ Fᶜ = μ (⋃ ω ∈ (Set.toFinite Fᶜ).toFinset, ({ω} : Set _)) := by rw [← hFc]
      _ ≤ ∑ ω ∈ (Set.toFinite Fᶜ).toFinset, μ {ω} := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun ω hω ↦ hsing ω ((Set.Finite.mem_toFinset _).mp hω)
  have hpt : ∀ ω ∈ F,
      (q - δ) - E.indicator (fun _ ↦ (1 : ℝ)) ω ≤
        (1 / (H.edgeSet.ncard : ℝ)) * (((subgraphPosteriorCount n H ω.2 : ℝ))⁻¹ *
          ∑ H' ∈ isoCopiesSubgraphs n H ω.2, ((ω.1 ⊓ H').edgeSet.ncard : ℝ)) := by
    intro ω hω
    have hZ_pos : (0 : ℝ) < subgraphPosteriorCount n H ω.2 := by
      rw [subgraphPosteriorCount_def]
      exact_mod_cast Finset.card_pos.mpr ⟨ω.1, mem_isoCopiesSubgraphs_iff.mpr hω⟩
    have hk_pos : (0 : ℝ) < H.edgeSet.ncard := by exact_mod_cast hH
    by_cases hE : ω ∈ E
    · rw [Set.indicator_of_mem hE]
      have hnn : 0 ≤ (1 / (H.edgeSet.ncard : ℝ)) * (((subgraphPosteriorCount n H ω.2 : ℝ))⁻¹ *
          ∑ H' ∈ isoCopiesSubgraphs n H ω.2, ((ω.1 ⊓ H').edgeSet.ncard : ℝ)) :=
        mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hZ_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      linarith
    · rw [Set.indicator_of_notMem hE, sub_zero]
      have hgt : ∀ H' ∈ isoCopiesSubgraphs n H ω.2,
          (q - δ) * (H.edgeSet.ncard : ℝ) ≤ ((ω.1 ⊓ H').edgeSet.ncard : ℝ) := fun H' hH' ↦ by
        rw [mem_isoCopiesSubgraphs_iff] at hH'
        by_contra hle; push Not at hle; exact hE ⟨H', hH'.1, hH'.2, hle.le⟩
      have hsum_ge :
          (subgraphPosteriorCount n H ω.2 : ℝ) * ((q - δ) * (H.edgeSet.ncard : ℝ)) ≤
            ∑ H' ∈ isoCopiesSubgraphs n H ω.2, ((ω.1 ⊓ H').edgeSet.ncard : ℝ) := by
        rw [subgraphPosteriorCount_def, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hgt
      calc q - δ = (1 / (H.edgeSet.ncard : ℝ)) * ((q - δ) * (H.edgeSet.ncard : ℝ)) := by
            field_simp [hk_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← div_eq_inv_mul, le_div_iff₀ hZ_pos]; linarith)
            (by positivity)
  have hint_le : ∫ ω, ((q - δ) - E.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤
      (1 / (H.edgeSet.ncard : ℝ)) * ∫ ω, ((subgraphPosteriorCount n H ω.2 : ℝ))⁻¹ *
        ∑ H' ∈ isoCopiesSubgraphs n H ω.2, ((ω.1 ⊓ H').edgeSet.ncard : ℝ) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae Integrable.of_finite Integrable.of_finite
      (hF_ae.mono fun ω hω ↦ by simpa [mul_assoc] using hpt ω hω)
  have hlhs : ∫ ω, ((q - δ) - E.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ = (q - δ) - μ.real E := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_indicator (Set.toFinite E).measurableSet,
      setIntegral_const, smul_eq_mul, mul_one]
  rw [nishimori_plantedSubgraph hH p]; linarith

private lemma plantedSubgraphJoint_real_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) (p : unitInterval)
    (E : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n))) :
    (plantedSubgraphJoint n H p).real E =
      ∑ H₁ ∈ (Set.toFinite (isoCopies H)).toFinset, ((isoCopies H).ncard : ℝ)⁻¹ *
        (G(Fin n, p)).real {G₀ | (H₁, H₁ ⊔ G₀) ∈ E} := by
  classical
  let _ := isProbabilityMeasure_uniformOn_isoCopies H
  let hHfin := Set.toFinite (isoCopies H)
  let S : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) := {ω | (ω.1, ω.1 ⊔ ω.2) ∈ E}
  rw [plantedSubgraphJoint_def, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite E).measurableSet,
    show (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ (ω.1, ω.1 ⊔ ω.2)) ⁻¹' E = S from
      rfl, ← measureReal_def, ← integral_indicator_one (Set.toFinite S).measurableSet,
    integral_prod _ Integrable.of_finite]
  have hinner : ∀ H₁ : SimpleGraph (Fin n),
      (∫ G₀, S.indicator (1 : SimpleGraph (Fin n) × SimpleGraph (Fin n) → ℝ) (H₁, G₀)
        ∂G(Fin n, p)) = (G(Fin n, p)).real {G₀ | (H₁, H₁ ⊔ G₀) ∈ E} := fun H₁ ↦ by
    have hS' : (fun G₀ ↦ S.indicator
        (1 : SimpleGraph (Fin n) × SimpleGraph (Fin n) → ℝ) (H₁, G₀)) =
        {G₀ : SimpleGraph (Fin n) | (H₁, H₁ ⊔ G₀) ∈ E}.indicator 1 := by
      funext G₀; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, S]
    rw [hS', integral_indicator_one (Set.toFinite _).measurableSet]
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite]
  have hterm : ∀ H₁ : SimpleGraph (Fin n), (uniformOn (isoCopies H)).real {H₁} =
      if H₁ ∈ hHfin.toFinset then ((isoCopies H).ncard : ℝ)⁻¹ else 0 := fun H₁ ↦ by
    rw [measureReal_def, uniformOn_isoCopies_apply]
    by_cases h1 : H₁ ∈ isoCopies H
    · rw [show isoCopies H ∩ {H₁} = {H₁} by ext G; simp [h1], Set.ncard_singleton, Nat.cast_one,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div,
        ite_eq_left_iff.mpr fun h ↦ absurd ((Set.Finite.mem_toFinset hHfin).mpr h1) h]
    · rw [show isoCopies H ∩ {H₁} = ∅ by ext G; simp [h1], Set.ncard_empty, Nat.cast_zero,
        ENNReal.zero_div, ENNReal.toReal_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd ((Set.Finite.mem_toFinset hHfin).mp h) h1]
  simp_rw [smul_eq_mul, hterm, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Non-asymptotic small-overlap union bound for `lem:ease` (`appendix_iz.tex:317-339`), valid
for every `n`, `H` with `|H| > 0`, `q ∈ [0, 1)`, `ε ∈ (0, 1)`, and `δ > 0`. -/
lemma prob_small_overlap_le {n : ℕ} {H : SimpleGraph (Fin n)} (hH : 0 < H.edgeSet.ncard)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {p : unitInterval} {ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hp : (p : ℝ) ≤ (1 - ε) * phiTildeThresh n H q) :
    (plantedSubgraphJoint n H p).real
        {ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
          ∃ H' ∈ isoCopies H, H' ≤ ω.2 ∧
            ((ω.1 ⊓ H').edgeSet.ncard : ℝ) ≤ (q - δ) * (H.edgeSet.ncard : ℝ)} ≤
      ((H.edgeSet.ncard + 1 : ℕ) : ℝ) * (4 * (H.support.ncard : ℝ)) ^ H.support.ncard *
        (1 - ε) ^ (δ * (H.edgeSet.ncard : ℝ)) := by
  classical
  let k := H.edgeSet.ncard; let v := H.support.ncard
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : H = ⊥ := Subsingleton.elim _ _; subst this; exact absurd hH (by simp)
    · exact hn
  obtain ⟨J, hJH, _, _, hJmin⟩ := exists_rhoTildeThresh_maximizer hH hq0 hq1
  let L := J.edgeSet.ncard; let vJ := J.support.ncard
  have hvJ_le : vJ ≤ v := Set.ncard_le_ncard (SimpleGraph.support_mono hJH) (Set.toFinite _)
  have hJL_le : L ≤ k := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hJH) (Set.toFinite _)
  let hJfin := Set.toFinite (isoCopies J); let hHfin := Set.toFinite (isoCopies H)
  let _ := isProbabilityMeasure_uniformOn_isoCopies J
  let E : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    {ω | ∃ H' ∈ isoCopies H, H' ≤ ω.2 ∧ ((ω.1 ⊓ H').edgeSet.ncard : ℝ) ≤ (q - δ) * (k : ℝ)}
  have hterm_bound : ∀ H₁ ∈ hHfin.toFinset,
      (G(Fin n, p)).real {G₀ | (H₁, H₁ ⊔ G₀) ∈ E} ≤
        ((k + 1 : ℕ) : ℝ) * (4 * (v : ℝ)) ^ v * (1 - ε) ^ (δ * (k : ℝ)) := by
    intro H₁ hH₁
    obtain ⟨iso₁⟩ := mem_isoCopies_iff.mp ((Set.Finite.mem_toFinset hHfin).mp hH₁)
    have hH₁v : H₁.support.ncard = v := (iso_support_ncard_eq iso₁).symm
    let Lset : Finset ℕ :=
      (Finset.range (k + 1)).filter (fun ℓ ↦ (ℓ : ℝ) ≤ (q - δ) * (k : ℝ) ∧ ℓ ≤ L)
    have hsub_ev : {G₀ : SimpleGraph (Fin n) | (H₁, H₁ ⊔ G₀) ∈ E} ⊆
        ⋃ ℓ ∈ Lset, ⋃ J' ∈ hJfin.toFinset.filter (fun J' ↦ (J' ⊓ H₁).edgeSet.ncard = ℓ),
          {G₀ : SimpleGraph (Fin n) | J' \ H₁ ≤ G₀} := by
      intro G₀ ⟨H', hH'mem, hH'le, hcard⟩
      obtain ⟨φ⟩ := mem_isoCopies_iff.mp hH'mem
      let J' : SimpleGraph (Fin n) := J.map φ.toEmbedding
      have hJ'mem : J' ∈ hJfin.toFinset := by
        refine (Set.Finite.mem_toFinset hJfin).mpr ((mem_isoCopies_iff).mpr ⟨⟨φ.toEquiv, ?_⟩⟩)
        intro a b; simp only [J']
        exact ⟨fun ⟨_, _, _, hab, ha, hb⟩ ↦ φ.injective ha ▸ φ.injective hb ▸ hab,
          fun hab ↦ ⟨φ.injective.ne (J.ne_of_adj hab), a, b, hab, rfl, rfl⟩⟩
      have hJ'leH' : J' ≤ H' := fun u v ⟨_, _, _, hab, ha, hb⟩ ↦
        ha ▸ hb ▸ φ.map_rel_iff.mpr (hJH hab)
      have hdiff_le : J' \ H₁ ≤ G₀ := fun u v huv ↦
        (hJ'leH'.trans hH'le huv.1).elim (fun h ↦ absurd h huv.2) id
      let ℓ := (J' ⊓ H₁).edgeSet.ncard
      have hℓ_leL : ℓ ≤ L := by
        obtain ⟨isoJ⟩ := mem_isoCopies_iff.mp ((Set.Finite.mem_toFinset hJfin).mp hJ'mem)
        exact (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inf_le_left)
          (Set.toFinite _)).trans_eq (iso_edgeSet_ncard_eq isoJ).symm
      have hℓ_le_qδ : (ℓ : ℝ) ≤ (q - δ) * (k : ℝ) :=
        (Nat.cast_le.mpr (by
          change (J' ⊓ H₁).edgeSet.ncard ≤ (H₁ ⊓ H').edgeSet.ncard
          rw [inf_comm J' H₁]
          exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (inf_le_inf_left H₁ hJ'leH'))
            (Set.toFinite _))).trans hcard
      refine Set.mem_iUnion.mpr ⟨ℓ, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hℓ_leL.trans hJL_le)), hℓ_le_qδ, hℓ_leL⟩,
        Set.mem_iUnion.mpr ⟨J', Set.mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨hJ'mem, rfl⟩, hdiff_le⟩⟩⟩⟩
    have hmeas_union : (G(Fin n, p)).real {G₀ | (H₁, H₁ ⊔ G₀) ∈ E} ≤
        ∑ ℓ ∈ Lset, ∑ J' ∈ hJfin.toFinset.filter (fun J' ↦ (J' ⊓ H₁).edgeSet.ncard = ℓ),
          (G(Fin n, p)).real {G₀ | J' \ H₁ ≤ G₀} :=
      (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _))
    have hℓ_bound : ∀ ℓ ∈ Lset,
        (∑ J' ∈ hJfin.toFinset.filter (fun J' ↦ (J' ⊓ H₁).edgeSet.ncard = ℓ),
          (G(Fin n, p)).real {G₀ | J' \ H₁ ≤ G₀}) ≤
          (4 * (v : ℝ)) ^ v * (1 - ε) ^ (δ * (k : ℝ)) := by
      intro ℓ hℓmem
      rcases Finset.mem_filter.mp hℓmem with ⟨_, hℓ_qδ, hℓ_L⟩
      have htermJ : ∀ J' ∈ hJfin.toFinset.filter (fun J' ↦ (J' ⊓ H₁).edgeSet.ncard = ℓ),
          (G(Fin n, p)).real {G₀ | J' \ H₁ ≤ G₀} = (p : ℝ) ^ (L - ℓ) := fun J' hJ' ↦ by
        rw [Finset.mem_filter] at hJ'
        obtain ⟨isoJ⟩ := mem_isoCopies_iff.mp ((Set.Finite.mem_toFinset hJfin).mp hJ'.1)
        have hdiff_eq : (J' \ H₁).edgeSet = (J' \ (J' ⊓ H₁)).edgeSet := by
          ext e; induction e using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, SimpleGraph.inf_adj]; tauto
        rw [binomialRandom_real_le p (J' \ H₁), hdiff_eq, edgeSet_sdiff_eq,
          Set.ncard_sdiff (SimpleGraph.edgeSet_mono inf_le_left) (Set.toFinite _),
          (iso_edgeSet_ncard_eq isoJ).symm, hJ'.2]
      rw [Finset.sum_congr rfl htermJ, Finset.sum_const, nsmul_eq_mul]
      have hcnt_eq :
          ((hJfin.toFinset.filter (fun J' ↦ (J' ⊓ H₁).edgeSet.ncard = ℓ)).card : ℝ) =
            ((isoCopies J).ncard : ℝ) *
              (uniformOn (isoCopies J)).real {J' | (J' ⊓ H₁).edgeSet.ncard = ℓ} := by
        have hM_pos : (0 : ℝ) < (isoCopies J).ncard := by
          exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (isoCopies_nonempty J)
        have hcard_inter :
            (hJfin.toFinset.filter (fun J' ↦ (J' ⊓ H₁).edgeSet.ncard = ℓ)).card =
              (isoCopies J ∩ {J' | (J' ⊓ H₁).edgeSet.ncard = ℓ}).ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext J'; simp
        rw [measureReal_def, uniformOn_isoCopies_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast, mul_div_cancel₀ _ hM_pos.ne', hcard_inter]
      rw [hcnt_eq]
      have hL_ge_δk : δ * (k : ℝ) ≤ ((L - ℓ : ℕ) : ℝ) := by rw [Nat.cast_sub hℓ_L]; linarith
      have hL_pos : 0 < L - ℓ := by
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hH
        exact_mod_cast lt_of_lt_of_le (mul_pos hδ hkpos) hL_ge_δk
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
      have hp1 : (p : ℝ) ≤ 1 - ε := by
        have hphi1 : phiTildeThresh n H q ≤ 1 := by
          rw [phiTildeThresh_of_lt_one H hq1]; exact edgeThresh_le_one hn1 _
        nlinarith [hε.2]
      have hp_pow_δ : (1 - ε) ^ (L - ℓ) ≤ (1 - ε) ^ (δ * (k : ℝ)) := by
        rw [← Real.rpow_natCast (1 - ε) (L - ℓ)]
        exact Real.rpow_le_rpow_of_exponent_ge h1ε_pos (sub_le_self 1 hε.1.le) hL_ge_δk
      have hmain_branch :
          ((isoCopies J).ncard : ℝ) *
              (uniformOn (isoCopies J)).real {J' | (J' ⊓ H₁).edgeSet.ncard = ℓ} *
              (p : ℝ) ^ (L - ℓ) ≤ (4 * (v : ℝ)) ^ v * (1 - ε) ^ (L - ℓ) := by
        by_cases h2v : 2 * v ≤ n
        · have hprob := prob_inter_isoCopies_eq_le H₁ J (hH₁v ▸ h2v) (hH₁v ▸ hvJ_le) hℓ_L
          rw [hH₁v] at hprob
          have hMJ : ((isoCopies J).ncard : ℝ) ≤ (n : ℝ) ^ vJ := by
            exact_mod_cast ncard_isoCopies_le_pow J
          obtain ⟨S₀, hS₀J, hS₀edge, hS₀supp⟩ := exists_subgraph_minOverlapVertices hℓ_L
          let w₀ := minOverlapVertices J ℓ
          have hw₀_le : w₀ ≤ vJ := minOverlapVertices_le_support hℓ_L
          have hS₀_card : (S₀.edgeSet.ncard : ℝ) ≤ q * (k : ℝ) := hS₀edge ▸
            hℓ_qδ.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k))
          have hphi_le : phiTildeThresh n H q ≤ edgeThresh n (rhoCut J S₀) := by
            rw [phiTildeThresh_of_lt_one H hq1]; exact edgeThresh_mono hn1 (hJmin S₀ hS₀J hS₀_card)
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hkey_p : (n : ℝ) ^ ((vJ : ℝ) - (w₀ : ℝ)) * (p : ℝ) ^ (L - ℓ) ≤
              (1 - ε) ^ (L - ℓ) := by
            rcases eq_or_lt_of_le hw₀_le with hw_eq | hw_lt
            · simpa [hw_eq] using pow_le_pow_left₀ p.2.1 hp1 (L - ℓ)
            · have hvdiff_pos : 0 < vJ - w₀ := by omega
              have hrho_val : rhoCut J S₀ = ((L - ℓ : ℕ) : ℝ≥0∞) / ((vJ - w₀ : ℕ) : ℝ≥0∞) := by
                rw [rhoCut_def, edgeSet_sdiff_eq,
                  Set.ncard_sdiff (SimpleGraph.edgeSet_mono hS₀J) (Set.toFinite _), hS₀edge,
                  Set.ncard_sdiff (SimpleGraph.support_mono hS₀J) (Set.toFinite _), hS₀supp]
              have hrho_ne0 : rhoCut J S₀ ≠ 0 := by
                rw [hrho_val]
                exact (ENNReal.div_pos (by exact_mod_cast hL_pos.ne')
                  (ENNReal.natCast_ne_top _)).ne'
              have hvdiff_ne0 : ((vJ - w₀ : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hvdiff_pos.ne'
              have hthresh_val : edgeThresh n (rhoCut J S₀) =
                  (n : ℝ) ^ (-(((vJ - w₀ : ℕ) : ℝ) / ((L - ℓ : ℕ) : ℝ))) := by
                rw [edgeThresh_def, ite_eq_right_iff.mpr fun h ↦ absurd h hrho_ne0, hrho_val,
                  ENNReal.inv_div (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl hvdiff_ne0),
                  ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
              have hp_pow_le : (p : ℝ) ^ (L - ℓ) ≤
                  (1 - ε) ^ (L - ℓ) * (n : ℝ) ^ (-((vJ - w₀ : ℕ) : ℝ)) := by
                have h1 := pow_le_pow_left₀ p.2.1
                  (hp.trans (mul_le_mul_of_nonneg_left (hphi_le.trans_eq hthresh_val) h1ε_pos.le))
                  (L - ℓ)
                rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at h1
                have hLne : ((L - ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
                rwa [show -(((vJ - w₀ : ℕ) : ℝ) / ((L - ℓ : ℕ) : ℝ)) * ((L - ℓ : ℕ) : ℝ) =
                    -((vJ - w₀ : ℕ) : ℝ) from by field_simp [hLne]] at h1
              exact (mul_le_mul_of_nonneg_left hp_pow_le (by positivity)).trans_eq (by
                rw [Nat.cast_sub hw_lt.le, mul_left_comm, ← Real.rpow_add hn_pos, add_neg_cancel,
                  Real.rpow_zero, mul_one])
          calc ((isoCopies J).ncard : ℝ) *
                (uniformOn (isoCopies J)).real {J' | (J' ⊓ H₁).edgeSet.ncard = ℓ} *
                (p : ℝ) ^ (L - ℓ)
              ≤ (n : ℝ) ^ vJ * ((4 * (v : ℝ)) ^ v * (n : ℝ) ^ (-(w₀ : ℝ))) * (p : ℝ) ^ (L - ℓ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hMJ hprob measureReal_nonneg (by positivity))
                  (pow_nonneg p.2.1 _)
            _ = (4 * (v : ℝ)) ^ v * ((n : ℝ) ^ ((vJ : ℝ) - (w₀ : ℝ)) * (p : ℝ) ^ (L - ℓ)) := by
                rw [← Real.rpow_natCast (n : ℝ) vJ, sub_eq_add_neg, Real.rpow_add hn_pos]; ring
            _ ≤ (4 * (v : ℝ)) ^ v * (1 - ε) ^ (L - ℓ) :=
                mul_le_mul_of_nonneg_left hkey_p (by positivity)
        · have hn_lt : n < 2 * v := by omega
          have hprob1 : (uniformOn (isoCopies J)).real {J' | (J' ⊓ H₁).edgeSet.ncard = ℓ} ≤ 1 :=
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          have hMJ : ((isoCopies J).ncard : ℝ) ≤ (4 * (v : ℝ)) ^ v := by
            exact_mod_cast (ncard_isoCopies_le_pow J).trans ((Nat.pow_le_pow_left hn_lt.le vJ).trans
              ((Nat.pow_le_pow_right (by omega) hvJ_le).trans (Nat.pow_le_pow_left (by omega) v)))
          exact (mul_le_mul (mul_le_mul hMJ hprob1 measureReal_nonneg (by positivity))
            (pow_le_pow_left₀ p.2.1 hp1 (L - ℓ)) (pow_nonneg p.2.1 _) (by positivity)).trans_eq
            (by rw [mul_one])
      exact hmain_branch.trans (mul_le_mul_of_nonneg_left hp_pow_δ (by positivity))
    exact hmeas_union.trans ((Finset.sum_le_sum hℓ_bound).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hLcard : (Lset.card : ℝ) ≤ (k + 1 : ℕ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLcard (by positivity))
        (Real.rpow_nonneg (sub_nonneg.mpr hε.2.le) _)))
  rw [plantedSubgraphJoint_real_eq_sum]
  have hM_pos : (0 : ℝ) < (isoCopies H).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (isoCopies_nonempty H)
  exact (Finset.sum_le_sum fun H₁ hH₁ ↦
    mul_le_mul_of_nonneg_left (hterm_bound H₁ hH₁) (by positivity)).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Set.ncard_eq_toFinset_card _ hHfin,
        mul_inv_cancel₀ hM_pos.ne', one_mul])

private lemma IsWeaklyDense.tendsto_error_term_zero {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n ↦ (((H n).edgeSet.ncard + 1 : ℕ) : ℝ) *
        (4 * ((H n).support.ncard : ℝ)) ^ (H n).support.ncard *
        (1 - ε) ^ (δ * ((H n).edgeSet.ncard : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  let c : ℝ := -Real.log (1 - ε)
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg h1ε_pos (sub_lt_self 1 hε.1))
  have hdc_pos : 0 < δ * c := mul_pos hδ hc_pos
  have hk_top := hH.tendsto_edgeSet_ncard
  let a : ℝ := (δ * c) / 4; have ha_pos : 0 < a := by positivity
  have hexp_bound : ∀ᶠ n in Filter.atTop,
      (((H n).edgeSet.ncard + 1 : ℕ) : ℝ) *
        (4 * ((H n).support.ncard : ℝ)) ^ (H n).support.ncard *
        (1 - ε) ^ (δ * ((H n).edgeSet.ncard : ℝ)) ≤
        Real.exp (-(δ * c / 4) * ((H n).edgeSet.ncard : ℝ)) := by
    have hk_large : ∀ᶠ n in Filter.atTop, (a - Real.log a) ≤ a * ((H n).edgeSet.ncard : ℝ) :=
      (hk_top.eventually_ge_atTop ((a - Real.log a) / a)).mono fun n hn ↦ by
        rwa [div_le_iff₀ ha_pos, mul_comm] at hn
    filter_upwards [hH.eventually_two_le_support, hH.eventually_edgeSet_ncard_pos,
      hH.eventually_mul_log_le (12 / (δ * c)), hk_large] with n hv hk hmul _
    set v := (H n).support.ncard; set k := (H n).edgeSet.ncard
    have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have h4v_pos : (0 : ℝ) < 4 * v := by positivity
    rw [← Real.exp_log (by positivity : 0 < (((k + 1 : ℕ) : ℝ) * (4 * (v : ℝ)) ^ v *
      (1 - ε) ^ (δ * (k : ℝ))))]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos h1ε_pos _).ne',
      Real.log_mul (by positivity) (pow_pos h4v_pos _).ne', Real.log_pow, Real.log_rpow h1ε_pos]
    have hlog_k : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * a * (k : ℝ) := by
      have hkp1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlog_le := Real.log_le_sub_one_of_pos (mul_pos ha_pos hkp1)
      rw [Real.log_mul ha_pos.ne' hkp1.ne'] at hlog_le; push_cast at hlog_le ⊢; linarith
    have hlog_4v : (v : ℝ) * Real.log (4 * (v : ℝ)) ≤ (δ * c / 4) * (k : ℝ) := by
      have hv2R : (2 : ℝ) ≤ v := by exact_mod_cast hv
      have hlog_le : Real.log (4 * (v : ℝ)) ≤ 3 * Real.log (v : ℝ) := by
        calc Real.log (4 * (v : ℝ)) ≤ Real.log ((v : ℝ) ^ 3) :=
              Real.log_le_log h4v_pos (by nlinarith [sq_nonneg ((v : ℝ) - 2)])
          _ = 3 * Real.log (v : ℝ) := by rw [Real.log_pow]; norm_num
      calc (v : ℝ) * Real.log (4 * (v : ℝ))
          ≤ (v : ℝ) * (3 * Real.log (v : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hvpos.le
        _ = (δ * c / 4) * ((12 / (δ * c)) * ((v : ℝ) * Real.log (v : ℝ))) := by
            field_simp [hdc_pos.ne']; ring
        _ ≤ (δ * c / 4) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hmul) (by positivity)
    have hlast : δ * (k : ℝ) * Real.log (1 - ε) = -(δ * c) * (k : ℝ) := by dsimp only [c]; ring
    rw [hlast]; dsimp only [a] at hlog_k; linarith
  have htend_neg : Filter.Tendsto (fun n ↦ -(δ * c / 4) * ((H n).edgeSet.ncard : ℝ))
      Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (hk_top.const_mul_atTop ha_pos)).congr
      fun n ↦ by dsimp only [Function.comp_apply, a]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp htend_neg) (Filter.Eventually.of_forall fun _ ↦ by positivity)
    hexp_bound

/-- Uniform-in-`q` sequential upper bound for `lem:ease` (`appendix_iz.tex:209-218, 304-340`):
holds for any sequence `q n ∈ [0, 1)` when `p n ≤ (1 - ε) * φ̃_{q_n}(H_n)`. -/
theorem thm_lem_ease_seq {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℕ → ℝ} (hq : ∀ᶠ n in Filter.atTop, q n ∈ Set.Ico (0 : ℝ) 1)
    {p : ℕ → unitInterval} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - ε) * phiTildeThresh n (H n) (q n)) :
    ∀ δ > 0, ∀ᶠ n in Filter.atTop, plantedSubgraphMMSE n (H n) (p n) ≤ 1 - q n + δ := by
  intro δ hδ
  have herr := (hH.tendsto_error_term_zero hε (half_pos hδ)).eventually_le_const (half_pos hδ)
  filter_upwards [hH.eventually_edgeSet_ncard_pos, hq, hp, herr] with n hk hqn hpn herr_n
  have h1 := plantedSubgraphMMSE_le_add_prob_small_overlap hk hqn.2 (half_pos hδ) (p n)
  have h2 := prob_small_overlap_le hk hqn.1 hqn.2 hε (half_pos hδ) hpn
  linarith

/-- Constant-`q` recovery upper bound (`lem:ease`, explicit `(1 - ε)` margin form). -/
theorem lem_ease_of_eventually_le {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - ε) * phiTildeThresh n (H n) q) :
    Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q := by
  have hseq := thm_lem_ease_seq hH (Filter.Eventually.of_forall fun _ ↦ hq) hε hp
  rw [Filter.limsup_le_iff'
    (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ plantedSubgraphMMSE_nonneg n (H n) (p n)))
    (Filter.isBoundedUnder_of ⟨1, fun n ↦ plantedSubgraphMMSE_le_one n (H n) (p n)⟩)]
  exact fun y hy ↦ (hseq (y - (1 - q)) (sub_pos.mpr hy)).mono fun n hn ↦ by linarith

private lemma lem_ease_of_lt_half {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval} {L : ℝ} (hL0 : 0 ≤ L)
    (hL1 : L < 1)
    (hev : ∀ᶠ n in Filter.atTop, (p n : ℝ) / phiTildeThresh n (H n) q < 1 - (1 - L) / 2) :
    Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q := by
  set ε : ℝ := (1 - L) / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [ε]; linarith, by dsimp only [ε]; linarith⟩
  refine lem_ease_of_eventually_le hH hq hε ?_
  filter_upwards [hev, hH.eventually_edgeSet_ncard_pos] with n hn hk
  exact ((div_lt_iff₀ (phiTildeThresh_pos hk hq.1 hq.2)).mp hn).le

/-- Constant-`q` recovery upper bound (`lem:ease`, `appendix_iz.tex:209-218`):
if `H = H_n` is weakly dense, `q ∈ [0, 1)`, and `limsup_n (p_n / φ̃_q) < 1` in `EReal`, then
`limsup_n MMSE_n(p_n) ≤ 1 - q`. -/
theorem lem_ease {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hp : Filter.limsup (fun n ↦ (((p n : ℝ) / phiTildeThresh n (H n) q : ℝ) : EReal))
      Filter.atTop < 1) :
    Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q := by
  let u : ℕ → EReal := fun n ↦ (((p n : ℝ) / phiTildeThresh n (H n) q : ℝ) : EReal)
  have hu0 : ∀ n, (0 : EReal) ≤ u n := fun n ↦ EReal.coe_nonneg.mpr
    (div_nonneg (p n).2.1 (by rw [phiTildeThresh_of_lt_one _ hq.2]; exact edgeThresh_nonneg n _))
  have hL_nn : (0 : EReal) ≤ Filter.limsup u Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall hu0).frequently
  set L : ℝ := (Filter.limsup u Filter.atTop).toReal
  have hL_coe : (L : EReal) = Filter.limsup u Filter.atTop :=
    EReal.coe_toReal hp.ne_top (lt_of_lt_of_le (by simp) hL_nn).ne'
  have hL1 : L < 1 := by rw [← EReal.coe_lt_coe_iff, hL_coe]; exact hp
  have hL_lt : Filter.limsup u Filter.atTop < (((1 - (1 - L) / 2 : ℝ) : EReal)) := by
    rw [← hL_coe, EReal.coe_lt_coe_iff]; linarith
  exact lem_ease_of_lt_half hH hq (EReal.toReal_nonneg hL_nn) hL1
    ((Filter.eventually_lt_of_limsup_lt hL_lt).mono fun _ h ↦ EReal.coe_lt_coe_iff.mp h)

/-- Constant-`q` recovery upper bound (`lem:ease`, real-valued `limsup` form with explicit
upper-boundedness guard against Mathlib's `sInf ∅ = 0`). -/
theorem lem_ease_real {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ (p n : ℝ) / phiTildeThresh n (H n) q))
    (hp : Filter.limsup (fun n ↦ (p n : ℝ) / phiTildeThresh n (H n) q) Filter.atTop < 1) :
    Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q := by
  have hL0 : 0 ≤ Filter.limsup (fun n ↦ (p n : ℝ) / phiTildeThresh n (H n) q) Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall fun n ↦ div_nonneg (p n).2.1
      (by rw [phiTildeThresh_of_lt_one _ hq.2]; exact edgeThresh_nonneg n _)).frequently hbdd
  exact lem_ease_of_lt_half hH hq hL0 hp (Filter.eventually_lt_of_limsup_lt (by linarith) hbdd)

/-- Recovery upper bound in terms of `φ_q` via minimax duality (`lem:ease` + `lem:minimax`). -/
theorem lem_ease_phiThresh {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hp : Filter.limsup (fun n ↦ (((p n : ℝ) / phiThresh n (H n) q : ℝ) : EReal))
      Filter.atTop < 1) :
    Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q :=
  lem_ease hH hq (by simpa only [phiTildeThresh_eq_phiThresh _ hq.1] using hp)

end PossibilityOfRecovery

end Papers.arxiv_2503_15723
