module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Esson, Eleftherios Kastis, Bernd
   Schulze, "Orientation-Reversing Crystallographic Rigidity", arXiv:2502.14392,
   https://arxiv.org/abs/2502.14392, DOI: https://doi.org/10.1007/s00454-026-00873-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14392.ExtensionsAux

/-!
# Preservation of Minimal Orbit Rigidity under Gained Extensions

This module proves the inductive base case ($K_1^1$) and extension theorems showing that gained
$0$-extensions, gained $1$-extensions (including the parallel-triple loop-$1$-extension subcase with
equal horizontal translation gains), and gained loop-$1$-extensions preserve minimal orbit rigidity
for planar wallpaper subgroups `H ≤ pmGroup` containing two linearly independent translations and a
reflection or glide reflection (unifying $pm$, $cm$, and $pg$). It also establishes the $pg$
horizontal-parity non-collinearity property for $1$-extensions on loops and deduces minimal rigidity
for all gain multigraphs constructible from $K_1^1$.

## Main declarations

* `isOrbitMinimallyRigid_of_isK11GainGraph`: every `H`-wallpaper-tight gain multigraph on $K_1^1$
  is minimally orbit rigid, with specializations to `pmGroup`, `cmGroup`, and `pgGroup`.
* `IsGainedZeroExt.isOrbitMinimallyRigid`: gained $0$-extensions preserve minimal orbit rigidity.
* `IsGainedLoopOneExt.isOrbitMinimallyRigid`: gained loop-$1$-extensions preserve minimal orbit
  rigidity.
* `IsGainedOneExt.isOrbitMinimallyRigid`: gained $1$-extensions preserve minimal orbit rigidity.
* `not_all_pmHoriz_eq_of_isGainedOneExt_pgGroup`: in `pgGroup`, a gained $1$-extension on a loop of
  an orbit-independent gain multigraph cannot give all three new edges equal horizontal translation
  components.
* `IsConstructibleFromK11.isOrbitMinimallyRigid` and specializations to `pmGroup`, `cmGroup`, and
  `pgGroup`: constructibility from a tight $K_1^1$ implies minimal orbit rigidity.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Section `\ref{ReflectiveSufficiency}` (`main.tex:271`
  for $K_1^1$, Proposition `\ref{ZeroExt}`, Proposition `\ref{OneExt}`, Proposition
  `\ref{LoopOneExt}`) and Section 5 (`main.tex:1068–1071`, parity obstruction for $pg$ and
  extension preservation for $cm$ and $pg$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open EuclideanGeometry Set
open scoped EuclideanGeometry Graph InnerProductSpace

/-! ### Base case ($K_1^1$) -/

section BaseCase

/-- **Base case ($K_1^1$)**: for `H ≤ pmGroup` satisfying the unified wallpaper hypotheses, every
`H`-wallpaper-tight gain multigraph on $K_1^1$ is minimally `(H, H.subtype)`-orbit rigid. -/
theorem isOrbitMinimallyRigid_of_isK11GainGraph {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M : Graph.GainGraph α β H} (hK11 : IsK11GainGraph M)
    (htight : IsWallpaperTight H M) :
    IsOrbitMinimallyRigid M H.subtype := by
  obtain ⟨v, l, hv, he, hl⟩ := isK11GainGraph_iff.mp hK11
  have hVfin : V(M.graph).Finite := hv ▸ finite_singleton v
  have hEfin : E(M.graph).Finite := he ▸ finite_singleton l.1
  let v₀ : V(M.graph) := ⟨v, hv ▸ mem_singleton v⟩
  have hVne : V(M.graph).Nonempty := ⟨v, v₀.2⟩
  have hcnt : E(M.graph).ncard + 1 = 2 * V(M.graph).ncard := by
    rw [hv, he, ncard_singleton, ncard_singleton]
  have hχ : subgroupReflectionSignHom hH (M.gain l) ≠ 1 :=
    (isWallpaperTight_iff_of_isK11GainGraph hH hv he hl).mp htight
  let g_pm : pmGroup := ⟨(M.gain l).1, hH (M.gain l).2⟩
  have hsign : pmSign g_pm = -1 :=
    (Int.units_eq_one_or (pmSign g_pm)).resolve_left hχ
  have hg_eq : (M.gain l).1 = pmElem (pmHoriz g_pm) (pmVert g_pm) (-1) := by
    simpa only [hsign] using pmGroup_eq_pmElem g_pm
  let p : V(M.graph) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ !₂[(0 : ℝ), (pmVert g_pm : ℝ) / 2 + 1]
  refine isOrbitMinimallyRigid_of_exists_config H hH hdet hT₁ hT₂ hR hVfin hEfin hVne hcnt p
    fun u hu ↦ ?_
  have ht : M.orient.tail l = v₀ :=
    Subtype.ext (mem_singleton_iff.mp (hv ▸ (M.orient.tail l).2))
  have hh : M.orient.head l = v₀ :=
    Subtype.ext (mem_singleton_iff.mp (hv ▸ (M.orient.head l).2))
  have hl0 := congrArg (fun f : E(M.graph) → ℝ ↦ f l) (LinearMap.mem_ker.mp hu)
  simp only [Pi.zero_apply, affineOrbitRigidityMap_apply, Subgroup.coe_subtype, ht, hh, hg_eq,
    isometryLinearPart_pmElem_apply, p, pmElem_apply, PiLp.inner_apply, Fin.sum_univ_two,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hl0
  have hu1 : u v₀ 1 = 0 := by linarith
  have hu_eq : u = (u v₀ 0) • (fun _ : V(M.graph) ↦ !₂[(1 : ℝ), 0]) := by
    ext w i
    have hw : w = v₀ := Subtype.ext (mem_singleton_iff.mp (hv ▸ w.2))
    rw [hw]
    fin_cases i <;> simp [hu1]
  rw [hu_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))

end BaseCase

/-! ### Gained $0$-extensions and gained loop-$1$-extensions -/

section ZeroAndLoopOneExtensions

/-- **Gained $0$-extension**: under the unified wallpaper hypotheses on `H ≤ pmGroup`, any gained
$0$-extension of a minimally `(H, H.subtype)`-orbit rigid gain multigraph is minimally orbit rigid.
-/
theorem IsGainedZeroExt.isOrbitMinimallyRigid {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M M' : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M H.subtype) (hext : IsGainedZeroExt M M') :
    IsOrbitMinimallyRigid M' H.subtype := by
  obtain ⟨v₀, hext₀⟩ := isGainedZeroExt_iff.mp hext
  obtain ⟨hv₀, hv₀_not, hdel, e₁, e₂, v₁, v₂, he₁₂, hinc, hlink₁, hlink₂⟩ :=
    isGainedZeroExtAt_iff.mp hext₀
  have hEfin := finite_edgeSet_of_isOrbitIndep hVfin hM.2
  have hMcnt := ncard_edgeSet_add_one_eq_of_isOrbitMinimallyRigid H hH hdet hT₁ hT₂ hR hVfin
    hVne hM
  have hinc_fin : (M'.graph.incidenceSet v₀).Finite := hinc ▸ (finite_singleton e₂.1).insert e₁.1
  have hinc_card : (M'.graph.incidenceSet v₀).ncard = 2 := by
    rw [hinc]; exact ncard_pair (Subtype.coe_ne_coe.mpr he₁₂)
  obtain ⟨hV'fin, hE'fin, hV_ins, _, hVcnt, hEcnt⟩ :=
    deleteVertex_counts hv₀ hdel hVfin hEfin hinc_fin
  have hM'cnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard := by omega
  let g₁ := M'.outwardGain v₀ e₁
  let g₂ := M'.outwardGain v₀ e₂
  have hptest : ∃ p_t : V(M.graph) → EuclideanSpace ℝ (Fin 2),
      g₁.1 (p_t v₁) ≠ g₂.1 (p_t v₂) := by
    classical
    by_cases hv₁₂ : v₁ = v₂
    · subst hv₁₂
      have hne_v : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
      have hg_ne : g₁.1 ≠ g₂.1 :=
        Subtype.coe_ne_coe.mpr (outwardGain_ne_of_parallel hne_v he₁₂ hlink₁ hlink₂)
      obtain ⟨x, hx⟩ := exists_pt_distinct_of_ne hg_ne
      exact ⟨fun _ ↦ x, hx⟩
    · refine ⟨fun v ↦ if v = v₁ then 0 else g₂.1⁻¹ (g₁.1 0 + !₂[(1 : ℝ), 0]), ?_⟩
      have hinv : g₂.1 (g₂.1⁻¹ (g₁.1 0 + !₂[(1 : ℝ), 0])) = g₁.1 0 + !₂[(1 : ℝ), 0] := by
        change (g₂.1 * g₂.1⁻¹) _ = _; rw [mul_inv_cancel]; rfl
      simp only [↓reduceIte, Ne.symm hv₁₂, hinv]
      intro heq
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      simp only [PiLp.add_apply, Matrix.cons_val_zero] at h0
      linarith
  obtain ⟨p_t, hp_t⟩ := hptest
  let P : MvPolynomial (V(M.graph) × Fin 2) ℝ :=
    (isometryCoordPoly g₁.1 v₁ 0 - isometryCoordPoly g₂.1 v₂ 0) ^ 2 +
      (isometryCoordPoly g₁.1 v₁ 1 - isometryCoordPoly g₂.1 v₂ 1) ^ 2
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    have hev : MvPolynomial.eval (configToCoord p_t) P = 0 := by rw [hP0, map_zero]
    simp only [P, map_add, map_pow, map_sub, eval_isometryCoordPoly] at hev
    have h0 : g₁.1 (p_t v₁) 0 - g₂.1 (p_t v₂) 0 = 0 := by
      nlinarith [sq_nonneg (g₁.1 (p_t v₁) 0 - g₂.1 (p_t v₂) 0),
        sq_nonneg (g₁.1 (p_t v₁) 1 - g₂.1 (p_t v₂) 1)]
    have h1 : g₁.1 (p_t v₁) 1 - g₂.1 (p_t v₂) 1 = 0 := by
      nlinarith [sq_nonneg (g₁.1 (p_t v₁) 0 - g₂.1 (p_t v₂) 0),
        sq_nonneg (g₁.1 (p_t v₁) 1 - g₂.1 (p_t v₂) 1)]
    apply hp_t; ext i; fin_cases i
    · change g₁.1 (p_t v₁) 0 = g₂.1 (p_t v₂) 0; linarith
    · change g₁.1 (p_t v₁) 1 = g₂.1 (p_t v₂) 1; linarith
  obtain ⟨p, hp_gen, hp_poly⟩ :=
    exists_isOrbitGeneric_and_mvPoly_ne_zero M H.subtype hVfin hEfin hP_ne
  simp only [P, map_add, map_pow, map_sub, eval_isometryCoordPoly] at hp_poly
  let q₁ := g₁.1 (p v₁)
  let q₂ := g₂.1 (p v₂)
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • (q₁ + q₂) + !₂[-(q₂ 1 - q₁ 1), q₂ 0 - q₁ 0]
  obtain ⟨p', hsub, hp'_v₀, hp'_M⟩ := exists_extConfig_spec hv₀ hv₀_not hV_ins p x₀
  refine isOrbitMinimallyRigid_of_exists_config H hH hdet hT₁ hT₂ hR hV'fin hE'fin ⟨v₀, hv₀⟩
    hM'cnt p' fun u' hu' ↦ ?_
  refine ker_le_span_horiz_of_ext H hH hdet hT₁ hT₂ hR hVne hv₀ hV_ins (hM.1 p hp_gen) hsub
    (fun w hw ↦ mem_ker_of_deleteVertex_eq hdel hsub hp'_M (fun _ ↦ rfl) hw)
    (fun u'' hu''_ker hu''_M ↦ ?_) hu'
  have hs₁ := outward_strain_eq_zero hu''_ker hv₀ (hsub v₁) (fun h ↦ hv₀_not (h ▸ v₁.2)) hlink₁
  have hs₂ := outward_strain_eq_zero hu''_ker hv₀ (hsub v₂) (fun h ↦ hv₀_not (h ▸ v₂.2)) hlink₂
  rw [hp'_v₀, hp'_M v₁, hu''_M v₁, map_zero, sub_zero] at hs₁
  rw [hp'_v₀, hp'_M v₂, hu''_M v₂, map_zero, sub_zero] at hs₂
  refine eq_zero_of_inner_eq_zero_of_det_ne_zero hs₁ hs₂ ?_
  have hdet_eq : (x₀ - q₁) 0 * (x₀ - q₂) 1 - (x₀ - q₁) 1 * (x₀ - q₂) 0 =
      (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 := by
    simp only [x₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hdet_eq]
  exact hp_poly

/-- **Gained loop-$1$-extension**: under the unified wallpaper hypotheses on `H ≤ pmGroup`, any
gained loop-$1$-extension of a minimally `(H, H.subtype)`-orbit rigid gain multigraph is minimally
orbit rigid. -/
theorem IsGainedLoopOneExt.isOrbitMinimallyRigid {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M M' : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M H.subtype) (hext : IsGainedLoopOneExt hH M M') :
    IsOrbitMinimallyRigid M' H.subtype := by
  obtain ⟨v₀, hext₀⟩ := isGainedLoopOneExtWith_iff.mp (isGainedLoopOneExt_iff.mp hext)
  obtain ⟨hv₀, hv₀_not, hdel, l, e, v₁, hinc, hl_loop, he_link, hχ⟩ :=
    isGainedLoopOneExtAtWith_iff.mp hext₀
  have hEfin := finite_edgeSet_of_isOrbitIndep hVfin hM.2
  have hMcnt := ncard_edgeSet_add_one_eq_of_isOrbitMinimallyRigid H hH hdet hT₁ hT₂ hR hVfin
    hVne hM
  have hne_v : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
  have hle_ne : l.1 ≠ e.1 := fun heq ↦ by
    rcases hl_loop.isLink_iff.mp (heq ▸ he_link) with ⟨_, h⟩ | ⟨h, _⟩ <;> exact hne_v h
  have hinc_fin : (M'.graph.incidenceSet v₀).Finite := hinc ▸ (finite_singleton e.1).insert l.1
  have hinc_card : (M'.graph.incidenceSet v₀).ncard = 2 := hinc ▸ ncard_pair hle_ne
  obtain ⟨hV'fin, hE'fin, hV_ins, _, hVcnt, hEcnt⟩ :=
    deleteVertex_counts hv₀ hdel hVfin hEfin hinc_fin
  have hM'cnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard := by omega
  obtain ⟨p, hp_gen⟩ := exists_isOrbitGeneric_of_finite_edge M H.subtype hEfin
  let gl_pm : pmGroup := ⟨(M'.gain l).1, hH (M'.gain l).2⟩
  have hsign : pmSign gl_pm = -1 := (Int.units_eq_one_or (pmSign gl_pm)).resolve_left hχ
  have hgl_eq : (M'.gain l).1 = pmElem (pmHoriz gl_pm) (pmVert gl_pm) (-1) := by
    simpa only [hsign] using pmGroup_eq_pmElem gl_pm
  let q₁ := (M'.outwardGain v₀ e).1 (p v₁)
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[q₁ 0 + 1, (pmVert gl_pm : ℝ) / 2 + 1]
  obtain ⟨p', hsub, hp'_v₀, hp'_M⟩ := exists_extConfig_spec hv₀ hv₀_not hV_ins p x₀
  refine isOrbitMinimallyRigid_of_exists_config H hH hdet hT₁ hT₂ hR hV'fin hE'fin ⟨v₀, hv₀⟩
    hM'cnt p' fun u' hu' ↦ ?_
  refine ker_le_span_horiz_of_ext H hH hdet hT₁ hT₂ hR hVne hv₀ hV_ins (hM.1 p hp_gen) hsub
    (fun w hw ↦ mem_ker_of_deleteVertex_eq hdel hsub hp'_M (fun _ ↦ rfl) hw)
    (fun u'' hu''_ker hu''_M ↦ ?_) hu'
  have hl_ends : M'.orient.tail l = ⟨v₀, hv₀⟩ ∧ M'.orient.head l = ⟨v₀, hv₀⟩ := by
    rcases hl_loop.isLink_iff.mp (M'.orient.isLink l) with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
      exact ⟨Subtype.ext ht.symm, Subtype.ext hh.symm⟩
  have hl0 := congrArg (fun f : E(M'.graph) → ℝ ↦ f l) (LinearMap.mem_ker.mp hu''_ker)
  simp only [Pi.zero_apply, affineOrbitRigidityMap_apply, Subgroup.coe_subtype, hl_ends.1,
    hl_ends.2, hp'_v₀, hgl_eq, isometryLinearPart_pmElem_apply, x₀, pmElem_apply,
    PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one] at hl0
  have hu''1 : u'' ⟨v₀, hv₀⟩ 1 = 0 := by linarith
  have he0 := outward_strain_eq_zero hu''_ker hv₀ (hsub v₁) hne_v he_link
  rw [hp'_v₀, hp'_M v₁, hu''_M v₁, map_zero, sub_zero] at he0
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    x₀, Matrix.cons_val_zero, Matrix.cons_val_one, hu''1] at he0
  have hu''0 : u'' ⟨v₀, hv₀⟩ 0 = 0 := by linarith
  ext i; fin_cases i
  · exact hu''0
  · exact hu''1

end ZeroAndLoopOneExtensions

/-! ### Gained $1$-extensions and `pgGroup` horizontal parity -/

section OneExtensions

/-- **Horizontal-parity obstruction for $1$-extensions in `pgGroup`**: if `e` is a loop in an
orbit-independent `pgGroup`-gain multigraph `M` and `e₁, e₂, e₃` are the new incident edges of a
gained $1$-extension removing `e`, then their outward gains cannot all share the same horizontal
translation component `pmHoriz`. -/
theorem not_all_pmHoriz_eq_of_isGainedOneExt_pgGroup {α β : Type*}
    {M M' : Graph.GainGraph α β pgGroup} (hind : IsOrbitIndep M pgGroup.subtype)
    {v₀ : α} {e : E(M.graph)} {e₁ e₂ e₃ : E(M'.graph)}
    (hloop : M.orient.tail e = M.orient.head e)
    (hgain_rel : (M'.outwardGain v₀ e₁)⁻¹ * M'.outwardGain v₀ e₂ = M.gain e) :
    ¬ (pmHoriz ⟨(M'.outwardGain v₀ e₁).1, pgGroup_le_pmGroup (M'.outwardGain v₀ e₁).2⟩ =
         pmHoriz ⟨(M'.outwardGain v₀ e₂).1, pgGroup_le_pmGroup (M'.outwardGain v₀ e₂).2⟩ ∧
       pmHoriz ⟨(M'.outwardGain v₀ e₂).1, pgGroup_le_pmGroup (M'.outwardGain v₀ e₂).2⟩ =
         pmHoriz ⟨(M'.outwardGain v₀ e₃).1, pgGroup_le_pmGroup (M'.outwardGain v₀ e₃).2⟩) := by
  intro ⟨h12, _⟩
  have hχ_loop := pmSign_gain_loop_eq_neg_one_of_isOrbitIndep pgGroup_le_pmGroup hind hloop
  rw [← hgain_rel, map_mul, map_inv] at hχ_loop
  have hsign_ne : subgroupReflectionSignHom pgGroup_le_pmGroup (M'.outwardGain v₀ e₁) ≠
      subgroupReflectionSignHom pgGroup_le_pmGroup (M'.outwardGain v₀ e₂) := fun heq ↦ by
    rw [heq, inv_mul_cancel] at hχ_loop
    exact absurd hχ_loop (by decide)
  exact pmHoriz_ne_of_pmSign_ne_pgGroup hsign_ne h12

/-- **Gained $1$-extension**: under the unified wallpaper hypotheses on `H ≤ pmGroup`, any gained
$1$-extension of a minimally `(H, H.subtype)`-orbit rigid gain multigraph is minimally orbit rigid.
-/
theorem IsGainedOneExt.isOrbitMinimallyRigid {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M M' : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M H.subtype) (hext : IsGainedOneExt M M') :
    IsOrbitMinimallyRigid M' H.subtype := by
  obtain ⟨v₀, hext₀⟩ := isGainedOneExt_iff.mp hext
  obtain ⟨hv₀, hv₀_not, e, e₁, e₂, e₃, v₃, he₁₂, he₂₃, he₁₃, hdel, hinc, hlink₁, hlink₂,
    hlink₃, hgain_rel⟩ := isGainedOneExtAt_iff.mp hext₀
  have hEfin := finite_edgeSet_of_isOrbitIndep hVfin hM.2
  have hMcnt := ncard_edgeSet_add_one_eq_of_isOrbitMinimallyRigid H hH hdet hT₁ hT₂ hR hVfin
    hVne hM
  let N := M.deleteEdge e.1
  have hVN_eq : V(N.graph) = V(M.graph) := by rw [M.deleteEdge_graph, Graph.vertexSet_deleteEdges]
  have hVNfin : V(N.graph).Finite := hVN_eq ▸ hVfin
  have hENfin : E(N.graph).Finite := hEfin.subset Graph.deleteEdges_le.edgeSet_mono
  have hENcnt : E(N.graph).ncard + 1 = E(M.graph).ncard := by
    rw [M.deleteEdge_graph, Graph.edgeSet_deleteEdges]
    exact ncard_sdiff_singleton_add_one e.2 hEfin
  have hinc_fin : (M'.graph.incidenceSet v₀).Finite :=
    hinc ▸ ((finite_singleton e₃.1).insert e₂.1).insert e₁.1
  have hinc_card : (M'.graph.incidenceSet v₀).ncard = 3 := by
    rw [hinc, ncard_insert_of_notMem, ncard_pair (Subtype.coe_ne_coe.mpr he₂₃)]
    simp [Subtype.coe_ne_coe.mpr he₁₂, Subtype.coe_ne_coe.mpr he₁₃]
  obtain ⟨hV'fin, hE'fin, hV_insN, _, hVcntN, hEcntN⟩ :=
    deleteVertex_counts hv₀ hdel hVNfin hENfin hinc_fin
  have hV_ins : V(M'.graph) = insert v₀ V(M.graph) := hVN_eq ▸ hV_insN
  have hVcnt : V(M'.graph).ncard = V(M.graph).ncard + 1 := hVN_eq ▸ hVcntN
  have hEcnt : E(M'.graph).ncard = E(N.graph).ncard + 3 := hinc_card ▸ hEcntN
  have hM'cnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard := by omega
  let v₁ := M.orient.tail e
  let v₂ := M.orient.head e
  let g₁ := M'.outwardGain v₀ e₁
  let g₂ := M'.outwardGain v₀ e₂
  let g₃ := M'.outwardGain v₀ e₃
  let p₁ : pmGroup := ⟨g₁.1, hH g₁.2⟩
  let p₂ : pmGroup := ⟨g₂.1, hH g₂.2⟩
  let p₃ : pmGroup := ⟨g₃.1, hH g₃.2⟩
  by_cases hspec : v₁ = v₂ ∧ v₂ = v₃ ∧ pmHoriz p₁ = pmHoriz p₂ ∧ pmHoriz p₂ = pmHoriz p₃
  · rcases hspec with ⟨hv₁₂, hv₂₃, ha₁₂, ha₂₃⟩
    have hχ_loop := pmSign_gain_loop_eq_neg_one_of_isOrbitIndep hH hM.2 hv₁₂
    rw [← hgain_rel, map_mul, map_inv] at hχ_loop
    have hε₁₂ : pmSign p₁ ≠ pmSign p₂ := fun heq ↦ by
      change (pmSign p₁)⁻¹ * pmSign p₂ = -1 at hχ_loop
      rw [heq, inv_mul_cancel] at hχ_loop
      exact absurd hχ_loop (by decide)
    have hε_cases : (pmSign p₃ = pmSign p₁ ∧ pmSign p₂ = -pmSign p₁) ∨
        (pmSign p₃ = pmSign p₂ ∧ pmSign p₁ = -pmSign p₂) := by
      rcases Int.units_eq_one_or (pmSign p₁) with h1 | h1 <;>
        rcases Int.units_eq_one_or (pmSign p₂) with h2 | h2 <;>
        rcases Int.units_eq_one_or (pmSign p₃) with h3 | h3 <;>
        first | exact absurd (h1.trans h2.symm) hε₁₂ | (simp only [h1, h2, h3]; decide)
    have hlink₂' : M'.graph.IsLink e₂.1 v₀ v₁.1 := hv₁₂ ▸ hlink₂
    have hlink₃' : M'.graph.IsLink e₃.1 v₀ v₁.1 := (hv₁₂.trans hv₂₃) ▸ hlink₃
    rcases hε_cases with ⟨h31, h21⟩ | ⟨h32, h12⟩
    · exact oneExt_same_horiz_aux H hH hdet hT₁ hT₂ hR hVfin hEfin hVne hM hv₀ hv₀_not hV'fin
        hE'fin hV_ins hM'cnt hv₁₂ hdel he₁₃ hlink₁ hlink₃' hlink₂' (pmGroup_eq_pmElem p₁)
        (by simpa only [← ha₁₂.trans ha₂₃, h31] using pmGroup_eq_pmElem p₃)
        (by simpa only [← ha₁₂, h21] using pmGroup_eq_pmElem p₂)
    · exact oneExt_same_horiz_aux H hH hdet hT₁ hT₂ hR hVfin hEfin hVne hM hv₀ hv₀_not hV'fin
        hE'fin hV_ins hM'cnt hv₁₂ hdel he₂₃ hlink₂' hlink₃' hlink₁ (pmGroup_eq_pmElem p₂)
        (by simpa only [← ha₂₃, h32] using pmGroup_eq_pmElem p₃)
        (by simpa only [ha₁₂, h12] using pmGroup_eq_pmElem p₁)
  · obtain ⟨p_t, hp_t⟩ := exists_ptest_collinDet_ne_zero hH hM.2 hv₀_not he₁₂ he₂₃ he₁₃ hlink₁
      hlink₂ hlink₃ hgain_rel hspec
    let P : MvPolynomial (V(M.graph) × Fin 2) ℝ :=
      (isometryCoordPoly g₂.1 v₂ 0 - isometryCoordPoly g₁.1 v₁ 0) *
        (isometryCoordPoly g₃.1 v₃ 1 - isometryCoordPoly g₁.1 v₁ 1) -
      (isometryCoordPoly g₂.1 v₂ 1 - isometryCoordPoly g₁.1 v₁ 1) *
        (isometryCoordPoly g₃.1 v₃ 0 - isometryCoordPoly g₁.1 v₁ 0)
    have hP_ne : P ≠ 0 := fun hP0 ↦ hp_t <| by
      have hev : MvPolynomial.eval (configToCoord p_t) P = 0 := by rw [hP0, map_zero]
      simpa only [P, map_sub, map_mul, eval_isometryCoordPoly] using hev
    obtain ⟨p, hp_gen, hp_poly⟩ :=
      exists_isOrbitGeneric_and_mvPoly_ne_zero M H.subtype hVfin hEfin hP_ne
    simp only [P, map_sub, map_mul, eval_isometryCoordPoly] at hp_poly
    let q₁ := g₁.1 (p v₁)
    let q₂ := g₂.1 (p v₂)
    let q₃ := g₃.1 (p v₃)
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (q₁ + q₂)
    obtain ⟨p', hsub, hp'_v₀, hp'_M⟩ := exists_extConfig_spec hv₀ hv₀_not hV_ins p x₀
    refine isOrbitMinimallyRigid_of_exists_config H hH hdet hT₁ hT₂ hR hV'fin hE'fin ⟨v₀, hv₀⟩
      hM'cnt p' fun u' hu' ↦ ?_
    refine ker_le_span_horiz_of_ext H hH hdet hT₁ hT₂ hR hVne hv₀ hV_ins (hM.1 p hp_gen) hsub
      (fun w hw ↦ ?_) (fun u'' hu''_ker hu''_M ↦ ?_) hu'
    · have hsubN : ∀ v : V((M.deleteEdge e.1).graph), v.1 ∈ V(M'.graph) := fun v ↦
        hsub ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩
      have hwN := mem_ker_of_deleteVertex_eq hdel hsubN
        (pN := fun v ↦ p ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩)
        (uN := fun v ↦ w ⟨v.1, hsubN v⟩)
        (fun v ↦ hp'_M ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩) (fun _ ↦ rfl) hw
      refine mem_ker_of_deleteEdge_and_single hwN ?_
      have hs₁ := outward_strain_eq_zero hw hv₀ (hsub v₁) (fun h ↦ hv₀_not (h ▸ v₁.2)) hlink₁
      have hs₂ := outward_strain_eq_zero hw hv₀ (hsub v₂) (fun h ↦ hv₀_not (h ▸ v₂.2)) hlink₂
      rw [hp'_v₀, hp'_M v₁] at hs₁
      rw [hp'_v₀, hp'_M v₂] at hs₂
      have hx₁ : x₀ - q₁ = (1 / 2 : ℝ) • (q₂ - q₁) := by
        ext i; simp only [x₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hx₂ : x₀ - q₂ = -((1 / 2 : ℝ) • (q₂ - q₁)) := by
        ext i; simp only [x₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]; ring
      rw [hx₁, real_inner_smul_left] at hs₁
      rw [hx₂, inner_neg_left, real_inner_smul_left] at hs₂
      have hsum : ⟪q₁ - q₂,
          isometryLinearPart g₁.1 (w ⟨v₁.1, hsub v₁⟩) -
            isometryLinearPart g₂.1 (w ⟨v₂.1, hsub v₂⟩)⟫_ℝ = 0 := by
        have hsub_u : isometryLinearPart g₁.1 (w ⟨v₁.1, hsub v₁⟩) -
            isometryLinearPart g₂.1 (w ⟨v₂.1, hsub v₂⟩) =
            (w ⟨v₀, hv₀⟩ - isometryLinearPart g₂.1 (w ⟨v₂.1, hsub v₂⟩)) -
              (w ⟨v₀, hv₀⟩ - isometryLinearPart g₁.1 (w ⟨v₁.1, hsub v₁⟩)) := by abel
        rw [← neg_sub q₂ q₁, inner_neg_left, hsub_u, inner_sub_right]
        linarith
      have hg₂_eq : g₂ = g₁ * M.gain e := by
        rw [← hgain_rel]
        exact (mul_inv_cancel_left g₁ g₂).symm
      have hq_diff : q₁ - q₂ =
          isometryLinearPart g₁.1 (p v₁ - (M.gain e).1 (p v₂)) := by
        dsimp only [q₁, q₂]
        rw [hg₂_eq, Subgroup.coe_mul, IsometryEquiv.mul_apply, isometryLinearPart_sub]
      have hw_diff : isometryLinearPart g₁.1 (w ⟨v₁.1, hsub v₁⟩) -
          isometryLinearPart g₂.1 (w ⟨v₂.1, hsub v₂⟩) =
          isometryLinearPart g₁.1
            (w ⟨v₁.1, hsub v₁⟩ - isometryLinearPart (M.gain e).1 (w ⟨v₂.1, hsub v₂⟩)) := by
        rw [hg₂_eq, Subgroup.coe_mul, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
          map_sub]
      rw [hq_diff, hw_diff, (isometryLinearPart g₁.1).inner_map_map] at hsum
      exact hsum
    · have hs₁ := outward_strain_eq_zero hu''_ker hv₀ (hsub v₁) (fun h ↦ hv₀_not (h ▸ v₁.2))
        hlink₁
      have hs₃ := outward_strain_eq_zero hu''_ker hv₀ (hsub v₃) (fun h ↦ hv₀_not (h ▸ v₃.2))
        hlink₃
      rw [hp'_v₀, hp'_M v₁, hu''_M v₁, map_zero, sub_zero] at hs₁
      rw [hp'_v₀, hp'_M v₃, hu''_M v₃, map_zero, sub_zero] at hs₃
      refine eq_zero_of_inner_eq_zero_of_det_ne_zero hs₁ hs₃ ?_
      have hdet_eq : (x₀ - q₁) 0 * (x₀ - q₃) 1 - (x₀ - q₁) 1 * (x₀ - q₃) 0 =
          -(1 / 2 : ℝ) * ((q₂ 0 - q₁ 0) * (q₃ 1 - q₁ 1) - (q₂ 1 - q₁ 1) * (q₃ 0 - q₁ 0)) := by
        simp only [x₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hdet_eq]
      exact mul_ne_zero (by norm_num) hp_poly

end OneExtensions

/-! ### Inductive constructibility from $K_1^1$ and wallpaper specializations -/

section ConstructibleAndSpecializations

/-- **Inductive sufficiency from $K_1^1$**: for `H ≤ pmGroup` satisfying the unified wallpaper
hypotheses, every `H`-gain multigraph constructible from an `H`-tight $K_1^1$ via gained $0$-,
$1$-, and loop-$1$-extensions is minimally `(H, H.subtype)`-orbit rigid. -/
theorem IsConstructibleFromK11.isOrbitMinimallyRigid {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M : Graph.GainGraph α β H} (hcons : IsConstructibleFromK11 hH M) :
    IsOrbitMinimallyRigid M H.subtype := by
  rw [isConstructibleFromK11_def] at hcons
  obtain ⟨M₀, hK11, htight₀, hsteps⟩ := hcons
  obtain ⟨v, _, hv, _, _⟩ := isK11GainGraph_iff.mp hK11
  have hbase : V(M₀.graph).Finite ∧ V(M₀.graph).Nonempty ∧
      IsOrbitMinimallyRigid M₀ H.subtype :=
    ⟨hv ▸ finite_singleton v, ⟨v, hv ▸ mem_singleton v⟩,
      isOrbitMinimallyRigid_of_isK11GainGraph H hH hdet hT₁ hT₂ hR hK11 htight₀⟩
  suffices hall : V(M.graph).Finite ∧ V(M.graph).Nonempty ∧ IsOrbitMinimallyRigid M H.subtype from
    hall.2.2
  induction hsteps with
  | refl => exact hbase
  | tail _ hstep ih =>
    obtain ⟨hVf, hVn⟩ := finite_and_nonempty_of_isGainedExtStep ih.1 hstep
    refine ⟨hVf, hVn, ?_⟩
    rcases isGainedExtStep_iff.mp hstep with h0 | h1 | hl1
    · exact h0.isOrbitMinimallyRigid H hH hdet hT₁ hT₂ hR ih.1 ih.2.1 ih.2.2
    · exact h1.isOrbitMinimallyRigid H hH hdet hT₁ hT₂ hR ih.1 ih.2.1 ih.2.2
    · exact IsGainedLoopOneExt.isOrbitMinimallyRigid H hH hdet hT₁ hT₂ hR ih.1 ih.2.1 ih.2.2
        (isGainedLoopOneExt_iff.mpr hl1)

/-- Every `pm`-tight gain multigraph on $K_1^1$ is minimally rigid for `pmGroup`. -/
theorem isOrbitMinimallyRigid_of_isK11GainGraph_pmGroup {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hK11 : IsK11GainGraph M) (htight : IsPmTight M) :
    IsOrbitMinimallyRigid M pmGroup.subtype :=
  isOrbitMinimallyRigid_of_isK11GainGraph pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ hK11
    ((isPmTight_iff_isWallpaperTight M).mp htight)

/-- Every `cm`-tight gain multigraph on $K_1^1$ is minimally rigid for `cmGroup`. -/
theorem isOrbitMinimallyRigid_of_isK11GainGraph_cmGroup {α β : Type*}
    {M : Graph.GainGraph α β cmGroup} (hK11 : IsK11GainGraph M) (htight : IsCmTight M) :
    IsOrbitMinimallyRigid M cmGroup.subtype :=
  isOrbitMinimallyRigid_of_isK11GainGraph cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩ hK11
    ((isCmTight_iff_isWallpaperTight M).mp htight)

/-- Every `pg`-tight gain multigraph on $K_1^1$ is minimally rigid for `pgGroup`. -/
theorem isOrbitMinimallyRigid_of_isK11GainGraph_pgGroup {α β : Type*}
    {M : Graph.GainGraph α β pgGroup} (hK11 : IsK11GainGraph M) (htight : IsPgTight M) :
    IsOrbitMinimallyRigid M pgGroup.subtype :=
  isOrbitMinimallyRigid_of_isK11GainGraph pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩ hK11
    ((isPgTight_iff_isWallpaperTight M).mp htight)

/-- Gained $0$-extensions preserve minimal rigidity for `pmGroup`. -/
theorem IsGainedZeroExt.isOrbitMinimallyRigid_pmGroup {α β : Type*}
    {M M' : Graph.GainGraph α β pmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pmGroup.subtype) (hext : IsGainedZeroExt M M') :
    IsOrbitMinimallyRigid M' pmGroup.subtype :=
  hext.isOrbitMinimallyRigid pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ hVfin hVne hM

/-- Gained $0$-extensions preserve minimal rigidity for `cmGroup`. -/
theorem IsGainedZeroExt.isOrbitMinimallyRigid_cmGroup {α β : Type*}
    {M M' : Graph.GainGraph α β cmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M cmGroup.subtype) (hext : IsGainedZeroExt M M') :
    IsOrbitMinimallyRigid M' cmGroup.subtype :=
  hext.isOrbitMinimallyRigid cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩ hVfin hVne hM

/-- Gained $0$-extensions preserve minimal rigidity for `pgGroup`. -/
theorem IsGainedZeroExt.isOrbitMinimallyRigid_pgGroup {α β : Type*}
    {M M' : Graph.GainGraph α β pgGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pgGroup.subtype) (hext : IsGainedZeroExt M M') :
    IsOrbitMinimallyRigid M' pgGroup.subtype :=
  hext.isOrbitMinimallyRigid pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩ hVfin hVne hM

/-- Gained $1$-extensions preserve minimal rigidity for `pmGroup`. -/
theorem IsGainedOneExt.isOrbitMinimallyRigid_pmGroup {α β : Type*}
    {M M' : Graph.GainGraph α β pmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pmGroup.subtype) (hext : IsGainedOneExt M M') :
    IsOrbitMinimallyRigid M' pmGroup.subtype :=
  hext.isOrbitMinimallyRigid pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ hVfin hVne hM

/-- Gained $1$-extensions preserve minimal rigidity for `cmGroup`. -/
theorem IsGainedOneExt.isOrbitMinimallyRigid_cmGroup {α β : Type*}
    {M M' : Graph.GainGraph α β cmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M cmGroup.subtype) (hext : IsGainedOneExt M M') :
    IsOrbitMinimallyRigid M' cmGroup.subtype :=
  hext.isOrbitMinimallyRigid cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩ hVfin hVne hM

/-- Gained $1$-extensions preserve minimal rigidity for `pgGroup`. -/
theorem IsGainedOneExt.isOrbitMinimallyRigid_pgGroup {α β : Type*}
    {M M' : Graph.GainGraph α β pgGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pgGroup.subtype) (hext : IsGainedOneExt M M') :
    IsOrbitMinimallyRigid M' pgGroup.subtype :=
  hext.isOrbitMinimallyRigid pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩ hVfin hVne hM

/-- Gained loop-$1$-extensions preserve minimal rigidity for `pmGroup`. -/
theorem IsGainedLoopOneExt.isOrbitMinimallyRigid_pmGroup {α β : Type*}
    {M M' : Graph.GainGraph α β pmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pmGroup.subtype) (hext : IsGainedLoopOneExt le_rfl M M') :
    IsOrbitMinimallyRigid M' pmGroup.subtype :=
  hext.isOrbitMinimallyRigid pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ hVfin hVne hM

/-- Gained loop-$1$-extensions preserve minimal rigidity for `cmGroup`. -/
theorem IsGainedLoopOneExt.isOrbitMinimallyRigid_cmGroup {α β : Type*}
    {M M' : Graph.GainGraph α β cmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M cmGroup.subtype)
    (hext : IsGainedLoopOneExt cmGroup_le_pmGroup M M') :
    IsOrbitMinimallyRigid M' cmGroup.subtype :=
  hext.isOrbitMinimallyRigid cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩ hVfin hVne hM

/-- Gained loop-$1$-extensions preserve minimal rigidity for `pgGroup`. -/
theorem IsGainedLoopOneExt.isOrbitMinimallyRigid_pgGroup {α β : Type*}
    {M M' : Graph.GainGraph α β pgGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pgGroup.subtype)
    (hext : IsGainedLoopOneExt pgGroup_le_pmGroup M M') :
    IsOrbitMinimallyRigid M' pgGroup.subtype :=
  hext.isOrbitMinimallyRigid pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩ hVfin hVne hM

/-- Every `pmGroup`-gain multigraph constructible from a `pm`-tight $K_1^1$ is minimally rigid. -/
theorem IsConstructibleFromK11.isOrbitMinimallyRigid_pmGroup {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hcons : IsConstructibleFromK11 le_rfl M) :
    IsOrbitMinimallyRigid M pmGroup.subtype :=
  hcons.isOrbitMinimallyRigid pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩

/-- Every `cmGroup`-gain multigraph constructible from a `cm`-tight $K_1^1$ is minimally rigid. -/
theorem IsConstructibleFromK11.isOrbitMinimallyRigid_cmGroup {α β : Type*}
    {M : Graph.GainGraph α β cmGroup} (hcons : IsConstructibleFromK11 cmGroup_le_pmGroup M) :
    IsOrbitMinimallyRigid M cmGroup.subtype :=
  hcons.isOrbitMinimallyRigid cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩

/-- Every `pgGroup`-gain multigraph constructible from a `pg`-tight $K_1^1$ is minimally rigid. -/
theorem IsConstructibleFromK11.isOrbitMinimallyRigid_pgGroup {α β : Type*}
    {M : Graph.GainGraph α β pgGroup} (hcons : IsConstructibleFromK11 pgGroup_le_pmGroup M) :
    IsOrbitMinimallyRigid M pgGroup.subtype :=
  hcons.isOrbitMinimallyRigid pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩

end ConstructibleAndSpecializations

end Papers.arxiv_2502_14392
