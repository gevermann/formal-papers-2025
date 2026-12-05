module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13162.SubspaceSpectrum

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Full-Intersection-Spectrum Subspaces of Finite Field Extensions

This module completes the formalization under standard Lean axioms of Castello–Polverino–Zullo
(*J. Combin. Theory Ser. A* **212** (2025), 106005, Theorem 1.2), characterizing `F`-subspaces
`S : Submodule F E` of dimension `ℓ = Module.finrank F S` (`1 ≤ ℓ`, `2 * ℓ ≤ Module.finrank F E`)
in a finite extension `E / F` satisfying `cyclicInterSpectrum S = Set.Icc 0 ℓ`, used in the
classification theorem of Castello, Santonastaso, and Scotti (`arXiv:2512.13162v1`).

## Main declarations

* `Papers.arxiv_2512_13162.cyclicInterSpectrum_eq_Icc_iff`: complete necessary and sufficient
  classification of full-intersection-spectrum subspaces into Type 1 (scaled cyclic power spans
  over `F`) and Type 2 (scaled hybrid quadratic-power subspaces over a quadratic intermediate
  field `K` when `Module.finrank F E` is even and `ℓ = 2 * l + 1` is odd).

## Source correspondence

* `main.tex`, proof of `\label{thm:classrankmetricFWS}` (lines
  1951–1961), invoking Castello–Polverino–Zullo (2025), Theorem 1.2:
  `cyclicInterSpectrum_eq_Icc_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_13162

/-! ### 1. Rank-One Extension Intersection Dimension Trichotomy -/

section Sandwich

variable {B E : Type*} [Field B] [Field E] [Algebra B E]

private lemma inf_smulSubspace_eq_bot_of_notMem {L : IntermediateField B E} {U : Submodule L E}
    {v : E} (hv : v ∉ U) {P : Submodule B E} (hPL : P ≤ L.toSubalgebra.toSubmodule) :
    U.restrictScalars B ⊓ smulSubspace v P = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxU, hxvP⟩
  rcases mem_smulSubspace.mp hxvP with ⟨p, hpP, rfl⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  · exfalso
    have hmem : (⟨p, hPL hpP⟩ : L)⁻¹ • (v * p) ∈ U := U.smul_mem _ hxU
    have heq : (⟨p, hPL hpP⟩ : L)⁻¹ • (v * p) = v := by
      change p⁻¹ * (v * p) = v
      rw [mul_comm v p, inv_mul_cancel_left₀ hp0]
    exact hv (heq ▸ hmem)

private lemma finrank_sup_span_singleton_of_notMem [FiniteDimensional B E]
    {L : IntermediateField B E} (U : Submodule L E) {v : E} (hv : v ∉ U) :
    Module.finrank L ↥(U ⊔ Submodule.span L ({v} : Set E)) = Module.finrank L U + 1 := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (zero_mem _)
  have hbot : U ⊓ Submodule.span L ({v} : Set E) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxv⟩
    rcases Submodule.mem_span_singleton.mp hxv with ⟨a, rfl⟩
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact (hv (by simpa [inv_smul_smul₀ ha0] using U.smul_mem a⁻¹ hxU)).elim
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span L ({v} : Set E))
  rw [hbot, finrank_bot, add_zero, finrank_span_singleton hv0] at hgrass
  exact hgrass

private lemma sandwich_rank_bounds [FiniteDimensional B E] {L : IntermediateField B E}
    (U : Submodule L E) {v : E} (hv : v ∉ U) {α : E} (hα0 : α ≠ 0) :
    let W : Submodule L E := U ⊔ Submodule.span L ({v} : Set E)
    Module.finrank L ↥(U ⊓ smulSubspace α U) ≤ Module.finrank L ↥(W ⊓ smulSubspace α W) ∧
      Module.finrank L ↥(W ⊓ smulSubspace α W) ≤ Module.finrank L ↥(U ⊓ smulSubspace α U) + 2 ∧
      Module.finrank L ↥(W ⊓ smulSubspace α W) ≤ Module.finrank L U + 1 := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  intro W
  have hW_dim : Module.finrank L W = Module.finrank L U + 1 :=
    finrank_sup_span_singleton_of_notMem U hv
  have hle1 : Module.finrank L ↥(U ⊓ smulSubspace α U) ≤
      Module.finrank L ↥(W ⊓ smulSubspace α W) :=
    Submodule.finrank_mono (inf_le_inf le_sup_left (smulSubspace_mono α le_sup_left))
  have hle3 : Module.finrank L ↥(W ⊓ smulSubspace α W) ≤ Module.finrank L U + 1 :=
    (Submodule.finrank_mono inf_le_left).trans_eq hW_dim
  have hsup_mono : Module.finrank L ↥(U ⊔ smulSubspace α U) ≤
      Module.finrank L ↥(W ⊔ smulSubspace α W) :=
    Submodule.finrank_mono (sup_le_sup le_sup_left (smulSubspace_mono α le_sup_left))
  have hgU := Submodule.finrank_sup_add_finrank_inf_eq U (smulSubspace α U)
  have hgW := Submodule.finrank_sup_add_finrank_inf_eq W (smulSubspace α W)
  rw [finrank_smulSubspace_of_ne_zero hα0] at hgU hgW
  rw [hW_dim] at hgW
  exact ⟨hle1, by omega, hle3⟩

private lemma le_restrictScalars_sup_span_singleton {L : IntermediateField B E}
    (U : Submodule L E) {v : E} {P : Submodule B E} (hPL : P ≤ L.toSubalgebra.toSubmodule)
    {S : Submodule B E} (hS : S = U.restrictScalars B ⊔ smulSubspace v P) :
    S ≤ (U ⊔ Submodule.span L ({v} : Set E)).restrictScalars B := by
  rw [hS]
  refine sup_le (Submodule.restrictScalars_mono B le_sup_left) (le_trans ?_
    (Submodule.restrictScalars_mono B
      (le_sup_right : Submodule.span L ({v} : Set E) ≤ U ⊔ Submodule.span L ({v} : Set E))))
  intro x hx
  rcases mem_smulSubspace.mp hx with ⟨p, hpP, rfl⟩
  change v * p ∈ Submodule.span L ({v} : Set E)
  rw [mul_comm]
  exact (Submodule.span L ({v} : Set E)).smul_mem ⟨p, hPL hpP⟩
    (Submodule.subset_span (Set.mem_singleton v))

private lemma mem_sup_smulSubspace_iff_mem {L : IntermediateField B E} {U : Submodule L E}
    {v : E} (hv : v ∉ U) {P : Submodule B E} (hPL : P ≤ L.toSubalgebra.toSubmodule)
    {S : Submodule B E} (hS : S = U.restrictScalars B ⊔ smulSubspace v P)
    {u : E} (hu : u ∈ U) (a : L) :
    u + a • v ∈ S ↔ (a : E) ∈ P := by
  rw [hS]
  refine ⟨fun hmem ↦ ?_, fun haP ↦ add_mem (Submodule.mem_sup_left hu)
    (Submodule.mem_sup_right (mem_smulSubspace.mpr ⟨(a : E), haP, mul_comm v (a : E)⟩))⟩
  rcases Submodule.mem_sup.mp hmem with ⟨u', hu', vp, hvp, heq⟩
  rcases mem_smulSubspace.mp hvp with ⟨p, hpP, rfl⟩
  by_cases hap : a = ⟨p, hPL hpP⟩
  · exact hap ▸ hpP
  · exfalso
    have hne : a - ⟨p, hPL hpP⟩ ≠ 0 := sub_ne_zero.mpr hap
    have hdiff : ((a - ⟨p, hPL hpP⟩ : L) : E) * v = u' - u := by
      have heq' : u' + v * p = u + (a : E) * v := heq
      rw [AddSubgroupClass.coe_sub]; dsimp only
      linear_combination -heq'
    have hdiff' : (a - ⟨p, hPL hpP⟩) • v = u' - u := hdiff
    have hmem_v : (a - ⟨p, hPL hpP⟩)⁻¹ • ((a - ⟨p, hPL hpP⟩) • v) ∈ U :=
      U.smul_mem (a - ⟨p, hPL hpP⟩)⁻¹ (hdiff' ▸ U.sub_mem hu' hu)
    rw [inv_smul_smul₀ hne] at hmem_v
    exact hv hmem_v

private lemma sandwich_case_zero [FiniteDimensional B E] {L : IntermediateField B E}
    (U : Submodule L E) {v : E} {P : Submodule B E} (hPL : P ≤ L.toSubalgebra.toSubmodule)
    {S : Submodule B E} (hS : S = U.restrictScalars B ⊔ smulSubspace v P) {α : E}
    (hkK : Module.finrank L ↥((U ⊔ Submodule.span L ({v} : Set E)) ⊓
        smulSubspace α (U ⊔ Submodule.span L ({v} : Set E))) =
      Module.finrank L ↥(U ⊓ smulSubspace α U)) :
    Module.finrank B ↥(S ⊓ smulSubspace α S) =
      Module.finrank B L * Module.finrank L ↥(U ⊓ smulSubspace α U) := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  set W : Submodule L E := U ⊔ Submodule.span L ({v} : Set E)
  have hWU : W ⊓ smulSubspace α W = U ⊓ smulSubspace α U :=
    (Submodule.eq_of_le_of_finrank_eq
      (inf_le_inf le_sup_left (smulSubspace_mono α le_sup_left)) hkK.symm).symm
  have hSW := le_restrictScalars_sup_span_singleton U hPL hS
  have hSU : U.restrictScalars B ≤ S := hS ▸ le_sup_left
  have hinf_eq : S ⊓ smulSubspace α S = (U ⊓ smulSubspace α U).restrictScalars B := by
    refine le_antisymm ?_ ?_
    · have hle : S ⊓ smulSubspace α S ≤ (W ⊓ smulSubspace α W).restrictScalars B := by
        rw [Submodule.restrictScalars_inf, restrictScalars_smulSubspace]
        exact inf_le_inf hSW (smulSubspace_mono α hSW)
      rwa [hWU] at hle
    · rw [Submodule.restrictScalars_inf, restrictScalars_smulSubspace]
      exact inf_le_inf hSU (smulSubspace_mono α hSU)
  rw [hinf_eq, finrank_restrictScalars_eq]

private lemma finrank_pullback_mul_in_field {L : IntermediateField B E}
    {P : Submodule B E} (hPL : P ≤ L.toSubalgebra.toSubmodule) (c : L) :
    let Q_c : Submodule B L :=
      { carrier := { η : L | (η : E) * (c : E) ∈ P }
        add_mem' := fun {x y} hx hy ↦ by
          change ((x + y : L) : E) * (c : E) ∈ P
          rw [AddMemClass.coe_add, add_mul]; exact P.add_mem hx hy
        zero_mem' := by change (0 : E) * (c : E) ∈ P; rw [zero_mul]; exact P.zero_mem
        smul_mem' := fun r {x} hx ↦ by
          change ((r • x : L) : E) * (c : E) ∈ P
          rw [SetLike.val_smul, smul_mul_assoc]; exact P.smul_mem r hx }
    (c = 0 → Module.finrank B Q_c = Module.finrank B L) ∧
      (c ≠ 0 → Module.finrank B Q_c = Module.finrank B P) := by
  intro Q_c
  refine ⟨fun hc0 ↦ ?_, fun hc0 ↦ ?_⟩
  · have htop : Q_c = ⊤ := by
      ext η; simp only [Submodule.mem_top, iff_true]
      change (η : E) * (c : E) ∈ P
      rw [hc0, ZeroMemClass.coe_zero, mul_zero]; exact P.zero_mem
    rw [htop]; exact finrank_top B L
  · have hcE : (c : E) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
    let e : Q_c ≃ₗ[B] P :=
      { toFun := fun η ↦ ⟨(η.1 : E) * (c : E), η.2⟩
        map_add' := fun x y ↦ Subtype.ext (by
          change ((x.1 + y.1 : L) : E) * (c : E) = (x.1 : E) * (c : E) + (y.1 : E) * (c : E)
          rw [AddMemClass.coe_add, add_mul])
        map_smul' := fun r x ↦ Subtype.ext (by
          change ((r • x.1 : L) : E) * (c : E) = r • ((x.1 : E) * (c : E))
          rw [SetLike.val_smul, smul_mul_assoc])
        invFun := fun p ↦ ⟨⟨p.1 * (c : E)⁻¹, L.mul_mem (hPL p.2) (L.inv_mem c.2)⟩, by
          change (p.1 * (c : E)⁻¹) * (c : E) ∈ P
          rw [inv_mul_cancel_right₀ hcE]; exact p.2⟩
        left_inv := fun η ↦ Subtype.ext (Subtype.ext (mul_inv_cancel_right₀ hcE (η.1 : E)))
        right_inv := fun p ↦ Subtype.ext (inv_mul_cancel_right₀ hcE p.1) }
    exact e.finrank_eq

private lemma sandwich_case_one [FiniteDimensional B E] {L : IntermediateField B E}
    (U : Submodule L E) {v : E} (hv : v ∉ U) {P : Submodule B E}
    (hPL : P ≤ L.toSubalgebra.toSubmodule) {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ smulSubspace v P) {α : E} (hα0 : α ≠ 0)
    (hkK : Module.finrank L ↥((U ⊔ Submodule.span L ({v} : Set E)) ⊓
        smulSubspace α (U ⊔ Submodule.span L ({v} : Set E))) =
      Module.finrank L ↥(U ⊓ smulSubspace α U) + 1) :
    ∃ t : ℕ, t ≤ Module.finrank B P ∧ 2 * Module.finrank B P ≤ Module.finrank B L + t ∧
      Module.finrank B ↥(S ⊓ smulSubspace α S) =
        Module.finrank B L * Module.finrank L ↥(U ⊓ smulSubspace α U) + t := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  set W : Submodule L E := U ⊔ Submodule.span L ({v} : Set E)
  set I_U : Submodule L E := U ⊓ smulSubspace α U
  set I_W : Submodule L E := W ⊓ smulSubspace α W
  have hle_UW : I_U ≤ I_W := inf_le_inf le_sup_left (smulSubspace_mono α le_sup_left)
  obtain ⟨z, hzW, hz_notU⟩ : ∃ z ∈ I_W, z ∉ I_U := by
    by_contra! hall
    have hdim := congrArg (fun M : Submodule L E ↦ Module.finrank L M) (le_antisymm hle_UW hall)
    omega
  have hz0 : z ≠ 0 := by rintro rfl; exact hz_notU (zero_mem _)
  have hIW_eq : I_W = I_U ⊔ Submodule.span L ({z} : Set E) := by
    have hle : I_U ⊔ Submodule.span L ({z} : Set E) ≤ I_W :=
      sup_le hle_UW (by rw [Submodule.span_singleton_le_iff_mem]; exact hzW)
    have hdim := finrank_sup_span_singleton_of_notMem I_U hz_notU
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hkK.symm)).symm
  rcases Submodule.mem_sup.mp hzW.1 with ⟨u₁, hu₁, vz₁, hvz₁, hzu₁⟩
  rcases Submodule.mem_span_singleton.mp hvz₁ with ⟨c₁, rfl⟩
  rcases mem_smulSubspace.mp hzW.2 with ⟨z', hz'W, hαz'⟩
  rcases Submodule.mem_sup.mp hz'W with ⟨u₂, hu₂, vz₂, hvz₂, hzu₂⟩
  rcases Submodule.mem_span_singleton.mp hvz₂ with ⟨c₂, rfl⟩
  have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra! hc0
    rcases hc0 with ⟨rfl, rfl⟩
    simp only [zero_smul, add_zero] at hzu₁ hzu₂
    exact hz_notU ⟨hzu₁ ▸ hu₁, mem_smulSubspace.mpr ⟨u₂, hu₂, hzu₂ ▸ hαz'⟩⟩
  let mkQ (c : L) : Submodule B L :=
    { carrier := { η : L | (η : E) * (c : E) ∈ P }
      add_mem' := fun {x y} hx hy ↦ by
        change ((x + y : L) : E) * (c : E) ∈ P
        rw [AddMemClass.coe_add, add_mul]; exact P.add_mem hx hy
      zero_mem' := by change (0 : E) * (c : E) ∈ P; rw [zero_mul]; exact P.zero_mem
      smul_mem' := fun r {x} hx ↦ by
        change ((r • x : L) : E) * (c : E) ∈ P
        rw [SetLike.val_smul, smul_mul_assoc]; exact P.smul_mem r hx }
  set Q₁ := mkQ c₁
  set Q₂ := mkQ c₂
  set Q := Q₁ ⊓ Q₂
  have hQ₁ := finrank_pullback_mul_in_field hPL c₁
  have hQ₂ := finrank_pullback_mul_in_field hPL c₂
  have hPL_dim : Module.finrank B P ≤ Module.finrank B L := Submodule.finrank_mono hPL
  have hQ₁_ge : Module.finrank B P ≤ Module.finrank B Q₁ := by
    by_cases h : c₁ = 0; · rw [hQ₁.1 h]; exact hPL_dim
    · rw [hQ₁.2 h]
  have hQ₂_ge : Module.finrank B P ≤ Module.finrank B Q₂ := by
    by_cases h : c₂ = 0; · rw [hQ₂.1 h]; exact hPL_dim
    · rw [hQ₂.2 h]
  have hQ_le : Module.finrank B Q ≤ Module.finrank B P := by
    rcases hc_ne with h1 | h2
    · exact (Submodule.finrank_mono inf_le_left).trans_eq (hQ₁.2 h1)
    · exact (Submodule.finrank_mono inf_le_right).trans_eq (hQ₂.2 h2)
  have hQ_lower : 2 * Module.finrank B P ≤ Module.finrank B L + Module.finrank B Q := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq Q₁ Q₂
    change Module.finrank B ↥(Q₁ ⊔ Q₂) + Module.finrank B Q = _ at hg
    have hsup_le : Module.finrank B ↥(Q₁ ⊔ Q₂) ≤ Module.finrank B L := Submodule.finrank_le _
    omega
  let zMap : L →ₗ[B] E :=
    { toFun := fun η ↦ η • z
      map_add' := fun x y ↦ add_smul x y z
      map_smul' := fun r x ↦ by
        change (r • x) • z = r • (x • z); rw [IsScalarTower.smul_assoc] }
  set Z_Q : Submodule B E := Q.map zMap
  have hZQ_dim : Module.finrank B Z_Q = Module.finrank B Q := by
    refine (LinearEquiv.ofBijective
      ((zMap.comp Q.subtype).codRestrict Z_Q fun η ↦
        Submodule.mem_map.mpr ⟨(η : L), η.2, rfl⟩) ⟨?_, ?_⟩).symm.finrank_eq
    · intro x y hxy
      have hval : ((x : L) : E) * z = ((y : L) : E) * z := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext (mul_right_cancel₀ hz0 hval))
    · rintro ⟨_, η, hη, rfl⟩; exact ⟨⟨η, hη⟩, rfl⟩
  refine ⟨Module.finrank B Q, hQ_le, hQ_lower, ?_⟩
  have hSW := le_restrictScalars_sup_span_singleton U hPL hS
  have hSW_α : smulSubspace α S ≤ (smulSubspace α W).restrictScalars B := by
    rw [restrictScalars_smulSubspace]
    exact smulSubspace_mono α hSW
  have hinf_eq : S ⊓ smulSubspace α S = I_U.restrictScalars B ⊔ Z_Q := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro x ⟨hxS, hxαS⟩
      have hxIW : x ∈ I_W := ⟨hSW hxS, hSW_α hxαS⟩
      rw [hIW_eq] at hxIW
      rcases Submodule.mem_sup.mp hxIW with ⟨w, hw, ηz, hηz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hηz with ⟨η, rfl⟩
      have hwS : w ∈ S := hS ▸ Submodule.mem_sup_left hw.1
      have hwαS : w ∈ smulSubspace α S := by
        rcases mem_smulSubspace.mp hw.2 with ⟨w', hw', rfl⟩
        exact mem_smulSubspace.mpr ⟨w', hS ▸ Submodule.mem_sup_left hw', rfl⟩
      have hηzS : η • z ∈ S := by simpa using S.sub_mem hxS hwS
      have hηzαS : η • z ∈ smulSubspace α S := by simpa using (smulSubspace α S).sub_mem hxαS hwαS
      have h1 : (η : E) * (c₁ : E) ∈ P := by
        have heq1 : η • z = η • u₁ + (η * c₁) • v := by rw [← hzu₁, smul_add, mul_smul]
        exact (mem_sup_smulSubspace_iff_mem hv hPL hS (U.smul_mem η hu₁) (η * c₁)).mp (heq1 ▸ hηzS)
      have h2 : (η : E) * (c₂ : E) ∈ P := by
        rcases mem_smulSubspace.mp hηzαS with ⟨y, hyS, hy_eq⟩
        have hy_val : y = η • u₂ + (η * c₂) • v := by
          apply mul_left_cancel₀ hα0
          rw [hy_eq, ← hαz', ← hzu₂]
          change (η : E) * (α * (u₂ + (c₂ : E) * v)) = α * ((η : E) * u₂ + ((η : E) * c₂) * v)
          ring
        exact (mem_sup_smulSubspace_iff_mem hv hPL hS (U.smul_mem η hu₂) (η * c₂)).mp (hy_val ▸ hyS)
      exact add_mem (Submodule.mem_sup_left hw)
        (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨η, ⟨h1, h2⟩, rfl⟩))
    · intro w hw
      refine ⟨hS ▸ Submodule.mem_sup_left hw.1, ?_⟩
      rcases mem_smulSubspace.mp hw.2 with ⟨w', hw', rfl⟩
      exact mem_smulSubspace.mpr ⟨w', hS ▸ Submodule.mem_sup_left hw', rfl⟩
    · rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
      change η • z ∈ S ⊓ smulSubspace α S
      have heq1 : η • z = η • u₁ + (η * c₁) • v := by rw [← hzu₁, smul_add, mul_smul]
      have heq2 : η • z = α * (η • u₂ + (η * c₂) • v) := by
        rw [← hαz', ← hzu₂]
        change (η : E) * (α * (u₂ + (c₂ : E) * v)) = α * ((η : E) * u₂ + ((η : E) * c₂) * v); ring
      exact ⟨heq1 ▸ (mem_sup_smulSubspace_iff_mem hv hPL hS (U.smul_mem η hu₁) (η * c₁)).mpr h1,
        mem_smulSubspace.mpr ⟨_,
          (mem_sup_smulSubspace_iff_mem hv hPL hS (U.smul_mem η hu₂) (η * c₂)).mpr h2,
          heq2.symm⟩⟩
  have hdisj : I_U.restrictScalars B ⊓ Z_Q = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hw, η, _, rfl⟩
    change η • z = 0
    by_cases hη0 : η = 0
    · simp [hη0]
    · exfalso
      have hw' : η • z ∈ I_U := hw
      exact hz_notU (by simpa [inv_smul_smul₀ hη0] using I_U.smul_mem η⁻¹ hw')
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (I_U.restrictScalars B) Z_Q
  rw [hdisj, finrank_bot, add_zero, ← hinf_eq, finrank_restrictScalars_eq, hZQ_dim] at hgrass
  exact hgrass

private lemma sandwich_case_two [FiniteDimensional B E] {L : IntermediateField B E}
    (U : Submodule L E) {v : E} (hv : v ∉ U) {P : Submodule B E}
    (hPL : P ≤ L.toSubalgebra.toSubmodule) {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ smulSubspace v P) {α : E} (hα0 : α ≠ 0)
    (hkK : Module.finrank L ↥((U ⊔ Submodule.span L ({v} : Set E)) ⊓
        smulSubspace α (U ⊔ Submodule.span L ({v} : Set E))) =
      Module.finrank L ↥(U ⊓ smulSubspace α U) + 2) :
    Module.finrank L ↥(U ⊓ smulSubspace α U) + 1 ≤ Module.finrank L U ∧
      Module.finrank B ↥(S ⊓ smulSubspace α S) =
        Module.finrank B L * Module.finrank L ↥(U ⊓ smulSubspace α U) +
          2 * Module.finrank B P := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (zero_mem _)
  set W : Submodule L E := U ⊔ Submodule.span L ({v} : Set E)
  obtain ⟨hb1, hb2, hb3⟩ := sandwich_rank_bounds U hv hα0
  change Module.finrank L ↥(W ⊓ smulSubspace α W) ≤ _ at hb2 hb3
  have hku : Module.finrank L ↥(U ⊓ smulSubspace α U) + 1 ≤ Module.finrank L U := by omega
  refine ⟨hku, ?_⟩
  have hW_dim := finrank_sup_span_singleton_of_notMem U hv
  have hgU := Submodule.finrank_sup_add_finrank_inf_eq U (smulSubspace α U)
  have hgW := Submodule.finrank_sup_add_finrank_inf_eq W (smulSubspace α W)
  rw [finrank_smulSubspace_of_ne_zero hα0] at hgU hgW
  rw [hW_dim, hkK] at hgW
  have hsup_eq : U ⊔ smulSubspace α U = W ⊔ smulSubspace α W :=
    Submodule.eq_of_le_of_finrank_eq
      (sup_le_sup le_sup_left (smulSubspace_mono α le_sup_left)) (by omega)
  have hv_mem : v ∈ U ⊔ smulSubspace α U :=
    hsup_eq.symm ▸ Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  have hαv_mem : α * v ∈ U ⊔ smulSubspace α U :=
    hsup_eq.symm ▸ Submodule.mem_sup_right (mem_smulSubspace.mpr
      ⟨v, Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), rfl⟩)
  rcases Submodule.mem_sup.mp hv_mem with ⟨u₀, hu₀, αu₀', hαu₀', hv_decomp⟩
  rcases mem_smulSubspace.mp hαu₀' with ⟨u₀', hu₀', rfl⟩
  rcases Submodule.mem_sup.mp hαv_mem with ⟨u₁, hu₁, αu₁', hαu₁', hαv_decomp⟩
  rcases mem_smulSubspace.mp hαu₁' with ⟨u₁', hu₁', rfl⟩
  set I_B : Submodule B E := (U ⊓ smulSubspace α U).restrictScalars B
  let φ : (I_B × P × P) →ₗ[B] ↥(S ⊓ smulSubspace α S) :=
    { toFun := fun ⟨w, x, y⟩ ↦
        ⟨(w.1 - x.1 * u₀ + y.1 * u₁) + v * x.1, by
          have hxL : x.1 ∈ L := hPL x.2
          have hyL : y.1 ∈ L := hPL y.2
          have h_inU : w.1 - x.1 * u₀ + y.1 * u₁ ∈ U :=
            add_mem (sub_mem w.2.1 (U.smul_mem ⟨x.1, hxL⟩ hu₀)) (U.smul_mem ⟨y.1, hyL⟩ hu₁)
          have h_inS : (w.1 - x.1 * u₀ + y.1 * u₁) + v * x.1 ∈ S :=
            hS ▸ add_mem (Submodule.mem_sup_left h_inU)
              (Submodule.mem_sup_right (mem_smulSubspace.mpr ⟨x.1, x.2, rfl⟩))
          rcases mem_smulSubspace.mp w.2.2 with ⟨w', hw'U, hw'_eq⟩
          have h_inU' : w' + x.1 * u₀' - y.1 * u₁' ∈ U :=
            sub_mem (add_mem hw'U (U.smul_mem ⟨x.1, hxL⟩ hu₀')) (U.smul_mem ⟨y.1, hyL⟩ hu₁')
          have h_inS' : (w' + x.1 * u₀' - y.1 * u₁') + v * y.1 ∈ S :=
            hS ▸ add_mem (Submodule.mem_sup_left h_inU')
              (Submodule.mem_sup_right (mem_smulSubspace.mpr ⟨y.1, y.2, rfl⟩))
          refine ⟨h_inS, mem_smulSubspace.mpr ⟨_, h_inS', ?_⟩⟩
          linear_combination hw'_eq + x.1 * hv_decomp - y.1 * hαv_decomp⟩
      map_add' := fun ⟨w₁, x₁, y₁⟩ ⟨w₂, x₂, y₂⟩ ↦ Subtype.ext (by
        simp only [AddMemClass.coe_add]; ring)
      map_smul' := fun r ⟨w, x, y⟩ ↦ Subtype.ext (by
        simp only [Prod.smul_mk, SetLike.val_smul, RingHom.id_apply, Algebra.smul_def]; ring) }
  have hdisj := inf_smulSubspace_eq_bot_of_notMem hv hPL
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨w₁, x₁, y₁⟩ ⟨w₂, x₂, y₂⟩ hφ ↦ ?_, fun ⟨z, hzS, hzαS⟩ ↦ ?_⟩
    · set dw := w₁ - w₂
      set dx := x₁ - x₂
      set dy := y₁ - y₂
      have h0 : φ (dw, dx, dy) = 0 := by
        change φ ((w₁, x₁, y₁) - (w₂, x₂, y₂)) = 0
        rw [map_sub, hφ, sub_self]
      have hval : (dw.1 - dx.1 * u₀ + dy.1 * u₁) + v * dx.1 = 0 := congrArg Subtype.val h0
      have hdxL : dx.1 ∈ L := hPL dx.2
      have hdyL : dy.1 ∈ L := hPL dy.2
      have h_inU : dw.1 - dx.1 * u₀ + dy.1 * u₁ ∈ U :=
        add_mem (sub_mem dw.2.1 (U.smul_mem ⟨dx.1, hdxL⟩ hu₀)) (U.smul_mem ⟨dy.1, hdyL⟩ hu₁)
      have hvdx_in : v * dx.1 ∈ U.restrictScalars B ⊓ smulSubspace v P :=
        ⟨by have : v * dx.1 = -(dw.1 - dx.1 * u₀ + dy.1 * u₁) := by linear_combination hval
            exact this ▸ U.neg_mem h_inU,
         mem_smulSubspace.mpr ⟨dx.1, dx.2, rfl⟩⟩
      rw [hdisj, Submodule.mem_bot] at hvdx_in
      have hdx0 : dx.1 = 0 := (mul_eq_zero.mp hvdx_in).resolve_left hv0
      rcases mem_smulSubspace.mp dw.2.2 with ⟨dw', hdw'U, hdw'_eq⟩
      have hval2 : α * ((dw' - dy.1 * u₁') + v * dy.1) = 0 := by
        have h1 : α * ((dw' - dy.1 * u₁') + v * dy.1) =
            (dw.1 - dx.1 * u₀ + dy.1 * u₁) + v * dx.1 := by
          rw [hdx0]; linear_combination hdw'_eq - dy.1 * hαv_decomp
        rw [h1, hval]
      have hval2' : (dw' - dy.1 * u₁') + v * dy.1 = 0 :=
        (mul_eq_zero.mp hval2).resolve_left hα0
      have hvdy_in : v * dy.1 ∈ U.restrictScalars B ⊓ smulSubspace v P :=
        ⟨by have : v * dy.1 = -(dw' - dy.1 * u₁') := by linear_combination hval2'
            exact this ▸ U.neg_mem (sub_mem hdw'U (U.smul_mem ⟨dy.1, hdyL⟩ hu₁')),
         mem_smulSubspace.mpr ⟨dy.1, dy.2, rfl⟩⟩
      rw [hdisj, Submodule.mem_bot] at hvdy_in
      have hdy0 : dy.1 = 0 := (mul_eq_zero.mp hvdy_in).resolve_left hv0
      have hdw0 : dw.1 = 0 := by rw [hdx0, hdy0] at hval; linear_combination hval
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hdw0))
        (Prod.ext (Subtype.ext (sub_eq_zero.mp hdx0)) (Subtype.ext (sub_eq_zero.mp hdy0)))
    · rw [hS] at hzS
      rcases Submodule.mem_sup.mp hzS with ⟨a, haU, vx, hvx, hza⟩
      rcases mem_smulSubspace.mp hvx with ⟨x, hxP, rfl⟩
      rcases mem_smulSubspace.mp hzαS with ⟨z', hz'S, hαz'⟩
      rw [hS] at hz'S
      rcases Submodule.mem_sup.mp hz'S with ⟨b, hbU, vy, hvy, hz'b⟩
      rcases mem_smulSubspace.mp hvy with ⟨y, hyP, rfl⟩
      have hxL : x ∈ L := hPL hxP
      have hyL : y ∈ L := hPL hyP
      set w_val := a + x * u₀ - y * u₁
      have hw_U : w_val ∈ U :=
        sub_mem (add_mem haU (U.smul_mem ⟨x, hxL⟩ hu₀)) (U.smul_mem ⟨y, hyL⟩ hu₁)
      have hw_αU : w_val ∈ smulSubspace α U := by
        refine mem_smulSubspace.mpr ⟨b - x * u₀' + y * u₁',
          add_mem (sub_mem hbU (U.smul_mem ⟨x, hxL⟩ hu₀')) (U.smul_mem ⟨y, hyL⟩ hu₁'), ?_⟩
        dsimp only [w_val]
        linear_combination α * hz'b + hαz' - hza - x * hv_decomp + y * hαv_decomp
      refine ⟨⟨⟨w_val, hw_U, hw_αU⟩, ⟨x, hxP⟩, ⟨y, hyP⟩⟩, Subtype.ext ?_⟩
      change (w_val - x * u₀ + y * u₁) + v * x = z
      dsimp only [w_val]; linear_combination hza
  have hfin := (LinearEquiv.ofBijective φ hbij).symm.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, finrank_restrictScalars_eq] at hfin
  omega

private lemma sandwich_trichotomy [FiniteDimensional B E] {L : IntermediateField B E}
    (U : Submodule L E) {v : E} (hv : v ∉ U) {P : Submodule B E}
    (hPL : P ≤ L.toSubalgebra.toSubmodule) {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ smulSubspace v P) {d_L u r₀ : ℕ}
    (hd : Module.finrank B L = d_L) (hu : Module.finrank L U = u)
    (hP : Module.finrank B P = r₀) {α : E} (hα0 : α ≠ 0) :
    let W : Submodule L E := U ⊔ Submodule.span L ({v} : Set E)
    let k := Module.finrank L ↥(U ⊓ smulSubspace α U)
    let K_dim := Module.finrank L ↥(W ⊓ smulSubspace α W)
    k ≤ u ∧ k ≤ K_dim ∧ K_dim ≤ k + 2 ∧ K_dim ≤ u + 1 ∧
      ((K_dim = k ∧ Module.finrank B ↥(S ⊓ smulSubspace α S) = d_L * k) ∨
       (K_dim = k + 1 ∧ ∃ t, t ≤ r₀ ∧ 2 * r₀ ≤ d_L + t ∧
          Module.finrank B ↥(S ⊓ smulSubspace α S) = d_L * k + t) ∨
       (K_dim = k + 2 ∧ k + 1 ≤ u ∧
          Module.finrank B ↥(S ⊓ smulSubspace α S) = d_L * k + 2 * r₀)) := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  intro W k K_dim
  have hku : k ≤ u := (Submodule.finrank_mono inf_le_left).trans_eq hu
  obtain ⟨hb1, hb2, hb3⟩ := sandwich_rank_bounds U hv hα0
  change k ≤ K_dim at hb1; change K_dim ≤ k + 2 at hb2; change K_dim ≤ _ at hb3
  rw [hu] at hb3
  refine ⟨hku, hb1, hb2, hb3, ?_⟩
  have hcases : K_dim = k ∨ K_dim = k + 1 ∨ K_dim = k + 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hdim := sandwich_case_zero U hPL hS h0
    rw [hd] at hdim
    exact Or.inl ⟨h0, hdim⟩
  · obtain ⟨t, ht1, ht2, hdim⟩ := sandwich_case_one U hv hPL hS hα0 h1
    rw [hP] at ht1 ht2; rw [hd, hP] at *
    exact Or.inr (Or.inl ⟨h1, t, ht1, ht2, hdim⟩)
  · obtain ⟨hku1, hdim⟩ := sandwich_case_two U hv hPL hS hα0 h2
    rw [hu] at hku1; rw [hd, hP] at hdim
    exact Or.inr (Or.inr ⟨h2, hku1, hdim⟩)

end Sandwich

/-! ### 2. Necessity Step 1: Quadratic Reduction of Non-Vanishing Chains -/

section StepOne

variable {B E : Type*} [Field B] [Field E] [Algebra B E]

private lemma trich_val_not_eq_of_lt_half {d_L u r₀ k m : ℕ} (hu : 1 ≤ u)
    (hcase : 2 * r₀ + 2 ≤ d_L) (hku : k ≤ u) (hm : m = d_L * (u - 1) + (d_L - 1))
    (htr : m = d_L * k ∨ (∃ t, t ≤ r₀ ∧ 2 * r₀ ≤ d_L + t ∧ m = d_L * k + t) ∨
      (k + 1 ≤ u ∧ m = d_L * k + 2 * r₀)) : False := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, (Nat.sub_add_cancel hu).symm⟩
  obtain ⟨d', rfl⟩ : ∃ d', d_L = d' + 2 := ⟨d_L - 2, by omega⟩
  have hm' : m = (d' + 2) * u' + (d' + 1) := by simpa using hm
  rcases eq_or_lt_of_le hku with rfl | hk_lt
  · rw [mul_add, mul_one] at htr
    rcases htr with hd | ⟨t, -, -, hd⟩ | ⟨hk1, -⟩ <;> omega
  · have hk_le : (d' + 2) * k ≤ (d' + 2) * u' := Nat.mul_le_mul_left (d' + 2) (by omega)
    rcases htr with hd | ⟨t, ht1, -, hd⟩ | ⟨-, hd⟩ <;> omega

private lemma trich_val_not_r0_add_one {d_L r₀ k m : ℕ} (hd3 : 3 ≤ d_L)
    (hcond : 2 * r₀ = d_L ∨ (2 * r₀ = d_L + 1 ∧ 3 ≤ r₀)) (hm : m = r₀ + 1)
    (htr : m = d_L * k ∨ (∃ t, t ≤ r₀ ∧ 2 * r₀ ≤ d_L + t ∧ m = d_L * k + t) ∨
      m = d_L * k + 2 * r₀) : False := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rcases hcond with h1 | ⟨h1, h2⟩ <;> rcases htr with hd | ⟨t, ht1, -, hd⟩ | hd <;> omega
  · have hk_ge : d_L ≤ d_L * k := Nat.le_mul_of_pos_right d_L hk_pos
    rcases hcond with h1 | ⟨h1, h2⟩ <;> rcases htr with hd | ⟨t, -, -, hd⟩ | hd <;> omega

private lemma trich_val_not_one_of_gt_half {d_L r₀ k : ℕ} (hd3 : 3 ≤ d_L)
    (hcond : d_L + 2 ≤ 2 * r₀)
    (htr : 1 = d_L * k ∨ (∃ t, t ≤ r₀ ∧ 2 * r₀ ≤ d_L + t ∧ 1 = d_L * k + t) ∨
      1 = d_L * k + 2 * r₀) : False := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rcases htr with hd | ⟨t, -, ht2, hd⟩ | hd <;> omega
  · have hk_ge : d_L ≤ d_L * k := Nat.le_mul_of_pos_right d_L hk_pos
    rcases htr with hd | ⟨t, -, -, hd⟩ | hd <;> omega

private lemma step_one_not_two_mul_add_one [FiniteDimensional B E] {L : IntermediateField B E}
    (U : Submodule L E) {v : E} (hv : v ∉ U) {P : Submodule B E}
    (hPL : P ≤ L.toSubalgebra.toSubmodule) {V : Submodule B E}
    (hV : V = U.restrictScalars B ⊔ smulSubspace v P) {d_L u r₀ n : ℕ}
    (hd : Module.finrank B L = d_L) (hu : Module.finrank L U = u)
    (hP : Module.finrank B P = r₀) (hr₀ : 1 ≤ r₀) (hu_pos : 1 ≤ u)
    (hn : n = d_L * u + r₀)
    (hmem_spec : ∀ m, m ≤ n → ∃ α : E, α ≠ 0 ∧ Module.finrank B ↥(V ⊓ smulSubspace α V) = m)
    (hcase2 : 2 * r₀ + 1 = d_L) : False := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  set W : Submodule L E := U ⊔ Submodule.span L ({v} : Set E)
  have hW_dim : Module.finrank L W = u + 1 :=
    (finrank_sup_span_singleton_of_notMem U hv).trans (by rw [hu])
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, (Nat.sub_add_cancel hu_pos).symm⟩
  have hm1_le : d_L * u' + 2 * r₀ ≤ n := by rw [hn, mul_add, mul_one]; omega
  obtain ⟨α₀, hα₀0, hα₀dim⟩ := hmem_spec (d_L * u' + 2 * r₀) hm1_le
  obtain ⟨hku₀, -, -, -, htr₀⟩ := sandwich_trichotomy U hv hPL hV hd hu hP hα₀0
  set k₀ := Module.finrank L ↥(U ⊓ smulSubspace α₀ U)
  set K₀ := Module.finrank L ↥(W ⊓ smulSubspace α₀ W)
  have hK₀_full : k₀ = u' ∧ K₀ = u' + 2 := by
    rcases eq_or_lt_of_le hku₀ with hkeq | hk_lt
    · rw [hkeq, mul_add, mul_one] at htr₀
      rcases htr₀ with ⟨-, hd0⟩ | ⟨-, t, -, -, hd0⟩ | ⟨-, hk1, -⟩ <;> omega
    · rcases eq_or_lt_of_le (by omega : k₀ ≤ u') with hkeq | hk_lt2
      · rw [hkeq] at htr₀
        rcases htr₀ with ⟨-, hd0⟩ | ⟨-, t, ht1, -, hd0⟩ | ⟨hK, -, -⟩ <;> omega
      · obtain ⟨u'', rfl⟩ : ∃ u'', u' = u'' + 1 := ⟨u' - 1, by omega⟩
        have hk_le : d_L * k₀ ≤ d_L * u'' := Nat.mul_le_mul_left d_L (by omega)
        rw [mul_add, mul_one] at hα₀dim
        rcases htr₀ with ⟨-, hd0⟩ | ⟨-, t, ht1, -, hd0⟩ | ⟨-, -, hd0⟩ <;> omega
  have hα₀_stab : α₀ ∈ stabilizerField W :=
    (mem_stabilizerField_iff_finrank_inf_eq hα₀0).mpr (hK₀_full.2.trans hW_dim.symm)
  have hα₀_notL : α₀ ∉ (⊥ : IntermediateField L E) := by
    intro hbot
    have hk_full : k₀ = u' + 1 := by
      dsimp only [k₀]; rw [smulSubspace_eq_self_of_mem_bot hbot hα₀0 U, inf_idem, hu]
    omega
  have he_ge2 : 2 ≤ Module.finrank L ↥(stabilizerField W) :=
    two_le_finrank_of_notMem_bot hα₀_stab hα₀_notL
  have hm2_le : d_L * u' + 1 ≤ n := by rw [hn, mul_add, mul_one]; omega
  obtain ⟨β, hβ0, hβdim⟩ := hmem_spec (d_L * u' + 1) hm2_le
  obtain ⟨hkuβ, hkKβ, hKβ2, -, htrβ⟩ := sandwich_trichotomy U hv hPL hV hd hu hP hβ0
  set kβ := Module.finrank L ↥(U ⊓ smulSubspace β U)
  set Kβ := Module.finrank L ↥(W ⊓ smulSubspace β W)
  by_cases hβM : β ∈ stabilizerField W
  · have hKβ_eq : Kβ = u' + 2 :=
      ((mem_stabilizerField_iff_finrank_inf_eq hβ0).mp hβM).trans hW_dim
    rcases eq_or_lt_of_le hkuβ with hkeq | hk_lt
    · rw [hkeq, mul_add, mul_one] at htrβ
      rcases htrβ with ⟨-, hd0⟩ | ⟨-, t, -, -, hd0⟩ | ⟨-, hk1, -⟩ <;> omega
    · have hkβ_eq : kβ = u' := by omega
      rw [hkβ_eq] at htrβ
      rcases htrβ with ⟨hK, -⟩ | ⟨hK, -⟩ | ⟨-, -, hd0⟩ <;> omega
  · have hKβ_le : Kβ + Module.finrank L ↥(stabilizerField W) ≤ u' + 2 := by
      rw [← hW_dim]
      exact finrank_inf_smulSubspace_add_le_of_notMem_stabilizerField le_rfl hβ0 hβM
    rcases eq_or_lt_of_le (by omega : kβ ≤ u') with hkeq | hk_lt
    · rw [hkeq] at htrβ
      rcases htrβ with ⟨-, hd0⟩ | ⟨hK, -⟩ | ⟨hK, -⟩ <;> omega
    · obtain ⟨u'', rfl⟩ : ∃ u'', u' = u'' + 1 := ⟨u' - 1, by omega⟩
      have hk_le : d_L * kβ ≤ d_L * u'' := Nat.mul_le_mul_left d_L (by omega)
      rw [mul_add, mul_one] at hβdim
      rcases htrβ with ⟨-, hd0⟩ | ⟨-, t, ht1, -, hd0⟩ | ⟨-, -, hd0⟩ <;> omega

private lemma step_one_not_r0_two_d_three [FiniteDimensional B E] {L : IntermediateField B E}
    (U : Submodule L E) {v : E} (hv : v ∉ U) {P : Submodule B E}
    (hPL : P ≤ L.toSubalgebra.toSubmodule) {V : Submodule B E}
    (hV : V = U.restrictScalars B ⊔ smulSubspace v P) {u n : ℕ}
    (hd : Module.finrank B L = 3) (hu : Module.finrank L U = u)
    (hP : Module.finrank B P = 2) (hu_pos : 1 ≤ u) (hn : n = 3 * u + 2)
    (hmem_spec : ∀ m, m ≤ n → ∃ α : E, α ≠ 0 ∧ Module.finrank B ↥(V ⊓ smulSubspace α V) = m) :
    False := by
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  set W : Submodule L E := U ⊔ Submodule.span L ({v} : Set E)
  have hW_dim : Module.finrank L W = u + 1 :=
    (finrank_sup_span_singleton_of_notMem U hv).trans (by rw [hu])
  obtain ⟨α₁, hα₁0, hα₁dim⟩ := hmem_spec (3 * u) (by omega)
  obtain ⟨hku₁, -, -, -, htr₁⟩ := sandwich_trichotomy U hv hPL hV hd hu hP hα₁0
  set k₁ := Module.finrank L ↥(U ⊓ smulSubspace α₁ U)
  set K₁ := Module.finrank L ↥(W ⊓ smulSubspace α₁ W)
  have hkK₁ : k₁ = u ∧ K₁ = u := by
    rcases eq_or_lt_of_le hku₁ with hkeq | hk_lt
    · rw [hkeq] at htr₁
      rcases htr₁ with ⟨hK, -⟩ | ⟨-, t, -, ht2, hd0⟩ | ⟨-, hk1, -⟩
      · exact ⟨hkeq, hK⟩
      · omega
      · omega
    · rcases htr₁ with ⟨-, hd0⟩ | ⟨-, t, ht1, -, hd0⟩ | ⟨-, -, hd0⟩ <;> omega
  have hα₁_stab : α₁ ∈ stabilizerField U :=
    (mem_stabilizerField_iff_finrank_inf_eq hα₁0).mpr (hkK₁.1.trans hu.symm)
  have hα₁_notL : α₁ ∉ (⊥ : IntermediateField L E) := by
    intro hbot
    have hK_full : K₁ = u + 1 := by
      dsimp only [K₁]; rw [smulSubspace_eq_self_of_mem_bot hbot hα₁0 W, inf_idem, hW_dim]
    omega
  have heU_ge2 : 2 ≤ Module.finrank L ↥(stabilizerField U) :=
    two_le_finrank_of_notMem_bot hα₁_stab hα₁_notL
  obtain ⟨β, hβ0, hβdim⟩ := hmem_spec (3 * u - 1) (by omega)
  obtain ⟨hkuβ, -, -, -, htrβ⟩ := sandwich_trichotomy U hv hPL hV hd hu hP hβ0
  set kβ := Module.finrank L ↥(U ⊓ smulSubspace β U)
  by_cases hβM : β ∈ stabilizerField U
  · have hkβ_eq : kβ = u :=
      ((mem_stabilizerField_iff_finrank_inf_eq hβ0).mp hβM).trans hu
    rw [hkβ_eq] at htrβ
    rcases htrβ with ⟨-, hd0⟩ | ⟨-, t, -, -, hd0⟩ | ⟨-, hk1, -⟩ <;> omega
  · have hkβ_le : kβ + Module.finrank L ↥(stabilizerField U) ≤ u := by
      rw [← hu]
      exact finrank_inf_smulSubspace_add_le_of_notMem_stabilizerField le_rfl hβ0 hβM
    rcases htrβ with ⟨-, hd0⟩ | ⟨-, t, ht1, -, hd0⟩ | ⟨-, -, hd0⟩ <;> omega

/-- Polymorphic Step 1 of the necessity proof: if `V : Submodule B E` of `B`-dimension `n ≥ 2` has
`cyclicInterSpectrum V = Set.Icc 0 n` and `descChain μ V n ≠ ⊥` for some `μ ≠ 0` outside `⊥` with
`Module.finrank B ↥(V ⊓ smulSubspace μ V) = n - 1`, then `L = B(μ)` has `B`-degree `2` and `V`
decomposes as `U.restrictScalars B ⊔ Submodule.span B {v}` for an `L`-submodule `U` of positive
`L`-dimension `u` (`n = 2 * u + 1`) and `v ∉ U`. -/
private lemma step_one_quadratic_of_descChain_ne_bot [FiniteDimensional B E] {V : Submodule B E}
    {n : ℕ} (hn : 2 ≤ n) (hV_dim : Module.finrank B V = n)
    (hspec : cyclicInterSpectrum V = Set.Icc 0 n) {μ : E} (hμ0 : μ ≠ 0)
    (hμB : μ ∉ (⊥ : IntermediateField B E))
    (hdim1 : Module.finrank B ↥(V ⊓ smulSubspace μ V) = n - 1)
    (hne_bot : descChain μ V n ≠ ⊥) :
    let L := IntermediateField.adjoin B ({μ} : Set E)
    Module.finrank B L = 2 ∧
      ∃ (U : Submodule L E) (v : E),
        1 ≤ Module.finrank L U ∧
        n = 2 * Module.finrank L U + 1 ∧
        v ∉ U ∧
        V = U.restrictScalars B ⊔ Submodule.span B ({v} : Set E) ∧
        U.restrictScalars B ⊓ Submodule.span B ({v} : Set E) = ⊥ := by
  intro L
  obtain ⟨hd_ge2, r₀, U, v, V₀, hr₀_pos, hr₀_le, hu_pos, -, hv_notU, hV₀_span, _, hV₀_dim,
    hV_eq, hUV₀_bot⟩ := descChain_ne_bot_structure hμ0 hμB hn hV_dim hdim1 hne_bot
  have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
  have hv0 : v ≠ 0 := by rintro rfl; exact hv_notU (zero_mem _)
  obtain ⟨d_L, hd_eq⟩ : ∃ d_L, Module.finrank B L = d_L := ⟨_, rfl⟩
  obtain ⟨u, hu_eq⟩ : ∃ u, Module.finrank L U = u := ⟨_, rfl⟩
  rw [hd_eq] at hd_ge2 hr₀_le
  rw [hu_eq] at hu_pos
  set P : Submodule B E := Submodule.span B (Set.range (fun i : Fin r₀ ↦ μ ^ (i : ℕ)))
  have hPL : P ≤ L.toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact pow_mem (IntermediateField.subset_adjoin B ({μ} : Set E) (Set.mem_singleton μ)) (i : ℕ)
  have hvP_eq : smulSubspace v P = V₀ := by
    rw [hV₀_span, smulSubspace_span]; congr 1; ext x; simp [mul_comm v]
  have hP_dim : Module.finrank B P = r₀ := by
    rw [← finrank_smulSubspace_of_ne_zero hv0 P, hvP_eq, hV₀_dim]
  have hV_eqP : V = U.restrictScalars B ⊔ smulSubspace v P := by rw [hvP_eq, hV_eq]
  have hn_eq : n = d_L * u + r₀ := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (U.restrictScalars B) V₀
    rw [← hV_eq, hUV₀_bot, finrank_bot, add_zero, finrank_restrictScalars_eq, hd_eq, hu_eq,
      hV₀_dim, hV_dim] at hg
    exact hg
  have hmem_spec : ∀ m, m ≤ n → ∃ α : E, α ≠ 0 ∧ Module.finrank B ↥(V ⊓ smulSubspace α V) = m :=
    fun m hm ↦ mem_cyclicInterSpectrum.mp (hspec ▸ ⟨Nat.zero_le m, hm⟩)
  have hd_eq2 : d_L = 2 := by
    by_contra hd_ne2
    have hd3 : 3 ≤ d_L := by omega
    by_cases hc1 : 2 * r₀ + 2 ≤ d_L
    · have hm_le : d_L * (u - 1) + (d_L - 1) ≤ n := by
        obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, (Nat.sub_add_cancel hu_pos).symm⟩
        rw [Nat.add_sub_cancel, hn_eq, mul_add, mul_one]; omega
      obtain ⟨α, hα0, hαdim⟩ := hmem_spec _ hm_le
      obtain ⟨hku, -, -, -, ⟨-, h⟩ | ⟨-, t, h1, h2, h⟩ | ⟨-, hk1, h⟩⟩ :=
        sandwich_trichotomy U hv_notU hPL hV_eqP hd_eq hu_eq hP_dim hα0
      · exact trich_val_not_eq_of_lt_half hu_pos hc1 hku rfl (Or.inl (hαdim.symm.trans h))
      · exact trich_val_not_eq_of_lt_half hu_pos hc1 hku rfl
          (Or.inr (Or.inl ⟨t, h1, h2, hαdim.symm.trans h⟩))
      · exact trich_val_not_eq_of_lt_half hu_pos hc1 hku rfl
          (Or.inr (Or.inr ⟨hk1, hαdim.symm.trans h⟩))
    by_cases hc2 : 2 * r₀ + 1 = d_L
    · exact step_one_not_two_mul_add_one U hv_notU hPL hV_eqP hd_eq hu_eq hP_dim hr₀_pos hu_pos
        hn_eq hmem_spec hc2
    by_cases hc3 : 2 * r₀ = d_L
    · have hr₀2 : 2 ≤ r₀ := by omega
      have hm_le : r₀ + 1 ≤ n := by
        have hdu : d_L ≤ d_L * u := Nat.le_mul_of_pos_right d_L hu_pos
        omega
      obtain ⟨α, hα0, hαdim⟩ := hmem_spec (r₀ + 1) hm_le
      obtain ⟨-, -, -, -, ⟨-, h⟩ | ⟨-, t, h1, h2, h⟩ | ⟨-, -, h⟩⟩ :=
        sandwich_trichotomy U hv_notU hPL hV_eqP hd_eq hu_eq hP_dim hα0
      · exact trich_val_not_r0_add_one hd3 (Or.inl hc3) rfl (Or.inl (hαdim.symm.trans h))
      · exact trich_val_not_r0_add_one hd3 (Or.inl hc3) rfl
          (Or.inr (Or.inl ⟨t, h1, h2, hαdim.symm.trans h⟩))
      · exact trich_val_not_r0_add_one hd3 (Or.inl hc3) rfl (Or.inr (Or.inr (hαdim.symm.trans h)))
    by_cases hc4 : d_L + 2 ≤ 2 * r₀
    · obtain ⟨α, hα0, hαdim⟩ := hmem_spec 1 (by omega)
      obtain ⟨-, -, -, -, ⟨-, h⟩ | ⟨-, t, h1, h2, h⟩ | ⟨-, -, h⟩⟩ :=
        sandwich_trichotomy U hv_notU hPL hV_eqP hd_eq hu_eq hP_dim hα0
      · exact trich_val_not_one_of_gt_half hd3 hc4 (Or.inl (hαdim.symm.trans h))
      · exact trich_val_not_one_of_gt_half hd3 hc4
          (Or.inr (Or.inl ⟨t, h1, h2, hαdim.symm.trans h⟩))
      · exact trich_val_not_one_of_gt_half hd3 hc4 (Or.inr (Or.inr (hαdim.symm.trans h)))
    have h2r : 2 * r₀ = d_L + 1 := by omega
    by_cases hr₀3 : 3 ≤ r₀
    · have hm_le : r₀ + 1 ≤ n := by
        have hdu : d_L ≤ d_L * u := Nat.le_mul_of_pos_right d_L hu_pos
        omega
      obtain ⟨α, hα0, hαdim⟩ := hmem_spec (r₀ + 1) hm_le
      obtain ⟨-, -, -, -, ⟨-, h⟩ | ⟨-, t, h1, h2, h⟩ | ⟨-, -, h⟩⟩ :=
        sandwich_trichotomy U hv_notU hPL hV_eqP hd_eq hu_eq hP_dim hα0
      · exact trich_val_not_r0_add_one hd3 (Or.inr ⟨h2r, hr₀3⟩) rfl (Or.inl (hαdim.symm.trans h))
      · exact trich_val_not_r0_add_one hd3 (Or.inr ⟨h2r, hr₀3⟩) rfl
          (Or.inr (Or.inl ⟨t, h1, h2, hαdim.symm.trans h⟩))
      · exact trich_val_not_r0_add_one hd3 (Or.inr ⟨h2r, hr₀3⟩) rfl
          (Or.inr (Or.inr (hαdim.symm.trans h)))
    · have hr2 : r₀ = 2 := by omega
      have hd3' : d_L = 3 := by omega
      exact step_one_not_r0_two_d_three U hv_notU hPL hV_eqP (hd_eq.trans hd3') hu_eq
        (hP_dim.trans hr2) hu_pos (by rw [hn_eq, hd3', hr2]) hmem_spec
  have hr₀_eq1 : r₀ = 1 := by omega
  have hV₀_eq_span : V₀ = Submodule.span B ({v} : Set E) := by
    rw [hV₀_span, hr₀_eq1]; congr 1; ext x; simp
  exact ⟨hd_eq.trans hd_eq2, U, v, hu_eq.symm ▸ hu_pos,
    by rw [hu_eq, hn_eq, hd_eq2, hr₀_eq1], hv_notU, hV₀_eq_span ▸ hV_eq,
    hV₀_eq_span ▸ hUV₀_bot⟩

end StepOne

/-! ### 3. Necessity Step 2: Type 2 Structure Over the Quadratic Intermediate Field -/

section StepTwo

variable {B E : Type*} [Field B] [Field E] [Algebra B E]

private lemma odd_sandwich_forces_case_one [FiniteDimensional B E] {K : IntermediateField B E}
    (hK : Module.finrank B K = 2) (U : Submodule K E) {u : ℕ} (hu : Module.finrank K U = u)
    {v : E} (hv : v ∉ U) {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ Submodule.span B ({v} : Set E)) {α : E} (hα0 : α ≠ 0)
    {j : ℕ} (hdim : Module.finrank B ↥(S ⊓ smulSubspace α S) = 2 * j + 1) :
    Module.finrank K ↥(U ⊓ smulSubspace α U) = j ∧
      Module.finrank K ↥((U ⊔ Submodule.span K ({v} : Set E)) ⊓
        smulSubspace α (U ⊔ Submodule.span K ({v} : Set E))) = j + 1 := by
  set P : Submodule B E := Submodule.span B ({(1 : E)} : Set E)
  have hPK : P ≤ K.toSubalgebra.toSubmodule := by
    rw [Submodule.span_singleton_le_iff_mem]; exact K.one_mem
  have hP_dim : Module.finrank B P = 1 := finrank_span_singleton one_ne_zero
  have hS_P : S = U.restrictScalars B ⊔ smulSubspace v P := by
    rw [hS]; congr 1; rw [smulSubspace_span, Set.image_singleton, mul_one]
  obtain ⟨-, -, -, -, ⟨-, h0⟩ | ⟨hK1, t, ht1, -, h1⟩ | ⟨-, -, h2⟩⟩ :=
    sandwich_trichotomy U hv hPK hS_P hK hu hP_dim hα0
  · omega
  · exact ⟨by omega, by omega⟩
  · omega

private lemma cyclicInterSpectrum_U_eq_Icc [FiniteDimensional B E] {K : IntermediateField B E}
    (hK : Module.finrank B K = 2) (U : Submodule K E) {u : ℕ} (hu : Module.finrank K U = u)
    {v : E} (hv : v ∉ U) {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ Submodule.span B ({v} : Set E))
    (hspec : cyclicInterSpectrum S = Set.Icc 0 (2 * u + 1)) :
    cyclicInterSpectrum U = Set.Icc 0 u := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite B K E
  refine Set.Subset.antisymm (hu ▸ cyclicInterSpectrum_subset_Icc U) ?_
  rintro j ⟨_, hju⟩
  rcases eq_or_lt_of_le hju with rfl | hj_lt
  · exact hu ▸ finrank_mem_cyclicInterSpectrum U
  · have hmem : 2 * j + 1 ∈ cyclicInterSpectrum S := by rw [hspec]; exact ⟨by omega, by omega⟩
    rcases mem_cyclicInterSpectrum.mp hmem with ⟨α, hα0, hαdim⟩
    exact mem_cyclicInterSpectrum.mpr
      ⟨α, hα0, (odd_sandwich_forces_case_one hK U hu hv hS hα0 hαdim).1⟩

private lemma not_double_quadratic_decomposition [FiniteDimensional B E]
    {K : IntermediateField B E} (hK : Module.finrank B K = 2) {U : Submodule K E} {u : ℕ}
    (hu : Module.finrank K U = u) {v : E} {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ Submodule.span B ({v} : Set E))
    (hS_dim : Module.finrank B S = 2 * u + 1)
    (hspec : cyclicInterSpectrum S = Set.Icc 0 (2 * u + 1))
    (hspecU : cyclicInterSpectrum U = Set.Icc 0 u)
    {L' : IntermediateField K E} (hL'_dim : Module.finrank K L' = 2)
    {U' : Submodule L' E} {u' : ℕ} (hu'_pos : 1 ≤ u') (hu'_eq : Module.finrank L' U' = u')
    (hu_eq : u = 2 * u' + 1) {v' : E} (hv'_notU' : v' ∉ U')
    (hU_eq : U = U'.restrictScalars K ⊔ Submodule.span K ({v'} : Set E)) : False := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite B K E
  have _ : FiniteDimensional L' E := Module.Finite.of_restrictScalars_finite K L' E
  set W' : Submodule L' E := U' ⊔ Submodule.span L' ({v'} : Set E)
  have hW'_dim : Module.finrank L' W' = u' + 1 :=
    (finrank_sup_span_singleton_of_notMem U' hv'_notU').trans (by rw [hu'_eq])
  have hstab_triv : stabilizerField U' = ⊥ ∧ stabilizerField W' = ⊥ := by
    have hmem_odd : 2 * (u' - 1) + 1 ∈ cyclicInterSpectrum U := by
      rw [hspecU]; exact ⟨by omega, by omega⟩
    rcases mem_cyclicInterSpectrum.mp hmem_odd with ⟨δ, hδ0, hδdim⟩
    obtain ⟨hkδ, hKδ⟩ := odd_sandwich_forces_case_one hL'_dim U' hu'_eq hv'_notU' hU_eq hδ0 hδdim
    change Module.finrank L' ↥(W' ⊓ smulSubspace δ W') = u' - 1 + 1 at hKδ
    have hδ_notU' : δ ∉ stabilizerField U' := by
      rw [mem_stabilizerField_iff_finrank_inf_eq hδ0]; omega
    have hδ_notW' : δ ∉ stabilizerField W' := by
      rw [mem_stabilizerField_iff_finrank_inf_eq hδ0]; omega
    have h1 := finrank_inf_smulSubspace_add_le_of_notMem_stabilizerField
      (le_rfl : stabilizerField U' ≤ stabilizerField U') hδ0 hδ_notU'
    have h2 := finrank_inf_smulSubspace_add_le_of_notMem_stabilizerField
      (le_rfl : stabilizerField W' ≤ stabilizerField W') hδ0 hδ_notW'
    have hp1 : 0 < Module.finrank L' ↥(stabilizerField U') := Module.finrank_pos
    have hp2 : 0 < Module.finrank L' ↥(stabilizerField W') := Module.finrank_pos
    exact ⟨IntermediateField.finrank_eq_one_iff.mp (by omega),
      IntermediateField.finrank_eq_one_iff.mp (by omega)⟩
  have hmem_4u1 : 4 * u' + 1 ∈ cyclicInterSpectrum S := by
    rw [hspec]; exact ⟨by omega, by omega⟩
  rcases mem_cyclicInterSpectrum.mp hmem_4u1 with ⟨β, hβ0, hβdim⟩
  set U_B : Submodule B E := U.restrictScalars B
  have hUB_le_S : U_B ≤ S := hS ▸ le_sup_left
  have hUB_dim : Module.finrank B U_B = 4 * u' + 2 := by
    rw [finrank_restrictScalars_eq, hK, hu, hu_eq]; ring
  have hS_dim' : Module.finrank B S = 4 * u' + 3 := by rw [hS_dim, hu_eq]; ring
  have hJ1_dim : 4 * u' ≤ Module.finrank B ↥(U_B ⊓ smulSubspace β S) := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ smulSubspace β S) U_B
    have hsup_le : Module.finrank B ↥((S ⊓ smulSubspace β S) ⊔ U_B) ≤ 4 * u' + 3 :=
      (Submodule.finrank_mono (sup_le inf_le_left hUB_le_S)).trans_eq hS_dim'
    have hinf_eq : (S ⊓ smulSubspace β S) ⊓ U_B = U_B ⊓ smulSubspace β S := by
      rw [inf_comm, ← inf_assoc, inf_eq_left.mpr hUB_le_S]
    rw [hinf_eq, hβdim, hUB_dim] at hg; omega
  have hJ2_dim : 4 * u' - 1 ≤ Module.finrank B ↥((U ⊓ smulSubspace β U).restrictScalars B) := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq
      (U_B ⊓ smulSubspace β S) (smulSubspace β U_B)
    have hsup_le : Module.finrank B ↥((U_B ⊓ smulSubspace β S) ⊔ smulSubspace β U_B) ≤
        4 * u' + 3 :=
      (Submodule.finrank_mono (sup_le inf_le_right (smulSubspace_mono β hUB_le_S))).trans_eq
        ((finrank_smulSubspace_of_ne_zero hβ0 S).trans hS_dim')
    have hinf_eq : (U_B ⊓ smulSubspace β S) ⊓ smulSubspace β U_B =
        (U ⊓ smulSubspace β U).restrictScalars B := by
      rw [inf_assoc, inf_eq_right.mpr (smulSubspace_mono β hUB_le_S),
        Submodule.restrictScalars_inf, restrictScalars_smulSubspace]
    rw [hinf_eq, finrank_smulSubspace_of_ne_zero hβ0, hUB_dim] at hg; omega
  rw [finrank_restrictScalars_eq, hK] at hJ2_dim
  have hkU_le : Module.finrank K ↥(U ⊓ smulSubspace β U) ≤ 2 * u' + 1 :=
    (Submodule.finrank_mono inf_le_left).trans_eq (hu.trans hu_eq)
  have hkU_ne_full : Module.finrank K ↥(U ⊓ smulSubspace β U) ≠ 2 * u' + 1 := by
    intro hfull
    have hβ_stab : β ∈ stabilizerField U :=
      (mem_stabilizerField_iff_finrank_inf_eq hβ0).mpr (hfull.trans (hu.trans hu_eq).symm)
    have hβU : smulSubspace β U = U := (mem_stabilizerField_iff_smulSubspace_eq hβ0).mp hβ_stab
    have hUB_le_inf : U_B ≤ S ⊓ smulSubspace β S := by
      refine le_inf hUB_le_S ?_
      have : U_B = smulSubspace β U_B := by
        dsimp only [U_B]; rw [← restrictScalars_smulSubspace, hβU]
      rw [this]; exact smulSubspace_mono β hUB_le_S
    have hle := Submodule.finrank_mono hUB_le_inf
    omega
  have hkU_eq : Module.finrank K ↥(U ⊓ smulSubspace β U) = 2 * u' := by omega
  have hβ_notK : β ∉ (⊥ : IntermediateField K E) := by
    intro hbot
    rw [smulSubspace_eq_self_of_mem_bot hbot hβ0 U, inf_idem, hu, hu_eq] at hkU_eq; omega
  have hβ_inL' : β ∈ (⊥ : IntermediateField L' E) := by
    set P_K : Submodule K E := Submodule.span K ({(1 : E)} : Set E)
    have hPK_le : P_K ≤ L'.toSubalgebra.toSubmodule := by
      rw [Submodule.span_singleton_le_iff_mem]; exact L'.one_mem
    have hPK_dim : Module.finrank K P_K = 1 := finrank_span_singleton one_ne_zero
    have hU_PK : U = U'.restrictScalars K ⊔ smulSubspace v' P_K := by
      rw [hU_eq]; congr 1; rw [smulSubspace_span, Set.image_singleton, mul_one]
    obtain ⟨-, -, -, -, ⟨-, h0⟩ | ⟨-, t, ht1, -, h1⟩ | ⟨hK2, -, h2⟩⟩ :=
      sandwich_trichotomy U' hv'_notU' hPK_le hU_PK hL'_dim hu'_eq hPK_dim hβ0
    · have hk' : Module.finrank L' ↥(U' ⊓ smulSubspace β U') = u' := by omega
      exact hstab_triv.1 ▸ (mem_stabilizerField_iff_finrank_inf_eq hβ0).mpr (hk'.trans hu'_eq.symm)
    · have hk' : Module.finrank L' ↥(U' ⊓ smulSubspace β U') = u' := by omega
      exact hstab_triv.1 ▸ (mem_stabilizerField_iff_finrank_inf_eq hβ0).mpr (hk'.trans hu'_eq.symm)
    · have hK' : Module.finrank L' ↥((U' ⊔ Submodule.span L' ({v'} : Set E)) ⊓
          smulSubspace β (U' ⊔ Submodule.span L' ({v'} : Set E))) = u' + 1 := by omega
      exact hstab_triv.2 ▸ (mem_stabilizerField_iff_finrank_inf_eq hβ0).mpr (hK'.trans hW'_dim.symm)
  set W'_B : Submodule B E := (W'.restrictScalars K).restrictScalars B
  have hW'B_dim : Module.finrank B W'_B = 4 * u' + 4 := by
    rw [finrank_restrictScalars_eq, finrank_restrictScalars_eq, hK, hL'_dim, hW'_dim]; ring
  have hUB_le_W'B : U_B ≤ W'_B := by
    dsimp only [U_B, W'_B]
    refine Submodule.restrictScalars_mono B ?_
    rw [hU_eq]
    refine sup_le (Submodule.restrictScalars_mono K le_sup_left) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v')
  have hβW' : smulSubspace β W'_B = W'_B := by
    dsimp only [W'_B]
    rw [← restrictScalars_smulSubspace, ← restrictScalars_smulSubspace,
      smulSubspace_eq_self_of_mem_bot hβ_inL' hβ0 W']
  by_cases hvW' : v ∈ W'
  · have hS_le_W'B : S ≤ W'_B := by
      rw [hS]; refine sup_le hUB_le_W'B ?_
      rw [Submodule.span_singleton_le_iff_mem]; exact hvW'
    have hg := Submodule.finrank_sup_add_finrank_inf_eq S (smulSubspace β S)
    have hsup_le : Module.finrank B ↥(S ⊔ smulSubspace β S) ≤ 4 * u' + 4 :=
      (Submodule.finrank_mono (sup_le hS_le_W'B
        (hβW' ▸ smulSubspace_mono β hS_le_W'B))).trans_eq hW'B_dim
    rw [finrank_smulSubspace_of_ne_zero hβ0, hS_dim', hβdim] at hg; omega
  · have hinf_le : S ⊓ smulSubspace β S ≤ (U ⊓ smulSubspace β U).restrictScalars B := by
      intro x ⟨hxS, hxβS⟩
      rw [hS] at hxS
      rcases Submodule.mem_sup.mp hxS with ⟨u_x, hu_x, av, hav, rfl⟩
      rcases Submodule.mem_span_singleton.mp hav with ⟨a, rfl⟩
      rcases mem_smulSubspace.mp hxβS with ⟨y, hyS, hβy⟩
      rw [hS] at hyS
      rcases Submodule.mem_sup.mp hyS with ⟨u_y, hu_y, bv, hbv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbv with ⟨b, rfl⟩
      rcases IntermediateField.mem_bot.mp hβ_inL' with ⟨β₀, hβ₀⟩
      let toL' (r : B) : L' :=
        ⟨algebraMap B E r, L'.algebraMap_mem ⟨algebraMap B E r, K.algebraMap_mem r⟩⟩
      let cL' : L' := toL' a - toL' b * β₀
      have hc_smul : cL' • v = β₀ • u_y - u_x := by
        change (cL' : E) * v = (β₀ : E) * u_y - u_x
        have hβy' : β * (u_y + algebraMap B E b * v) = u_x + algebraMap B E a * v := by
          simpa only [Algebra.smul_def] using hβy
        have hβ₀' : (β₀ : E) = β := hβ₀
        have hcE : (cL' : E) = algebraMap B E a - algebraMap B E b * β := by
          rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hβ₀']
        rw [hcE, hβ₀']
        linear_combination -hβy'
      have hc0 : cL' = 0 := by
        by_contra hc_ne
        have hmem_W' : cL'⁻¹ • (cL' • v) ∈ W' :=
          W'.smul_mem cL'⁻¹ (hc_smul ▸ W'.sub_mem (W'.smul_mem β₀ (hUB_le_W'B hu_y))
            (hUB_le_W'B hu_x))
        rw [inv_smul_smul₀ hc_ne] at hmem_W'
        exact hvW' hmem_W'
      have hval : algebraMap B E a - algebraMap B E b * β = 0 := by
        have h0E : (cL' : E) = 0 := congrArg Subtype.val hc0
        have hβ₀' : (β₀ : E) = β := hβ₀
        rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hβ₀'] at h0E
        exact h0E
      have hb0 : b = 0 := by
        by_contra hb_ne
        have hβ_eq : β = algebraMap B E (a * b⁻¹) := by
          have hbE : algebraMap B E b ≠ 0 := (map_ne_zero (algebraMap B E)).mpr hb_ne
          apply mul_left_cancel₀ hbE
          rw [map_mul, map_inv₀, mul_comm (algebraMap B E a), mul_inv_cancel_left₀ hbE]
          linear_combination -hval
        exact hβ_notK (IntermediateField.mem_bot.mpr ⟨algebraMap B K (a * b⁻¹), hβ_eq.symm⟩)
      subst hb0
      rw [map_zero, zero_mul, sub_zero] at hval
      have ha0 : a = 0 := (map_eq_zero (algebraMap B E)).mp hval
      subst ha0
      simp only [zero_smul, add_zero] at hβy ⊢
      exact ⟨hu_x, mem_smulSubspace.mpr ⟨u_y, hu_y, hβy⟩⟩
    have hle := Submodule.finrank_mono hinf_le
    rw [finrank_restrictScalars_eq, hK, hkU_eq] at hle
    omega

private lemma descChain_U_eq_bot_of_ge_two [FiniteDimensional B E] {K : IntermediateField B E}
    (hK : Module.finrank B K = 2) {U : Submodule K E} {u : ℕ} (hu2 : 2 ≤ u)
    (hu : Module.finrank K U = u) {v : E} (hv : v ∉ U) {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ Submodule.span B ({v} : Set E))
    (hS_dim : Module.finrank B S = 2 * u + 1)
    (hspec : cyclicInterSpectrum S = Set.Icc 0 (2 * u + 1))
    {α : E} (hα0 : α ≠ 0) (hαK : α ∉ (⊥ : IntermediateField K E))
    (hdimU : Module.finrank K ↥(U ⊓ smulSubspace α U) = u - 1) :
    descChain α U u = ⊥ := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite B K E
  have hspecU := cyclicInterSpectrum_U_eq_Icc hK U hu hv hS hspec
  by_contra hne_bot
  obtain ⟨hL'_dim, U', v', hu'_pos, hu_eq, hv'_notU', hU_eq, -⟩ :=
    step_one_quadratic_of_descChain_ne_bot hu2 hu hspecU hα0 hαK hdimU hne_bot
  exact not_double_quadratic_decomposition hK hu hS hS_dim hspec hspecU hL'_dim hu'_pos rfl
    hu_eq hv'_notU' hU_eq

private def powSpan (K : IntermediateField B E) (m : ℕ) (γ : E) : Submodule K E :=
  Submodule.span K (Set.range (fun i : Fin m ↦ γ ^ (i : ℕ)))

private lemma powSpan_sup_smulSubspace (K : IntermediateField B E) {u : ℕ} (hu : 1 ≤ u) (γ : E) :
    powSpan K u γ ⊔ smulSubspace γ (powSpan K u γ) = powSpan K (u + 1) γ := by
  dsimp only [powSpan]
  rw [smulSubspace_span, ← Submodule.span_union]
  congr 1; ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_image]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨⟨i.1, by omega⟩, rfl⟩
    · exact ⟨⟨i.1 + 1, by omega⟩, by rw [pow_succ']⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k.1 < u
    · exact Or.inl ⟨⟨k.1, hk⟩, rfl⟩
    · have hku : k.1 = (u - 1) + 1 := by omega
      exact Or.inr ⟨γ ^ (u - 1), ⟨⟨u - 1, by omega⟩, rfl⟩, by rw [hku, pow_succ']⟩

private lemma powSpan_add_le (K : IntermediateField B E) (m : ℕ) (γ : E) (d : K) :
    powSpan K m (γ + (d : E)) ≤ powSpan K m γ := by
  dsimp only [powSpan]
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  dsimp only; rw [add_pow]
  refine sum_mem fun k hk ↦ ?_
  have hkm : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i.2
  have hterm : γ ^ k * (d : E) ^ (i.1 - k) * (i.1.choose k : E) =
      (d ^ (i.1 - k) * (i.1.choose k : K)) • γ ^ k := by
    change _ = (((d ^ (i.1 - k) * (i.1.choose k : K) : K) : E)) * γ ^ k
    push_cast; ring
  rw [hterm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hkm⟩, rfl⟩)

private lemma powSpan_sub_eq (K : IntermediateField B E) (m : ℕ) (α : E) (d : K) :
    powSpan K m (α - (d : E)) = powSpan K m α := by
  refine le_antisymm ?_ ?_
  · have h1 := powSpan_add_le K m α (-d)
    rwa [NegMemClass.coe_neg, ← sub_eq_add_neg] at h1
  · have h2 := powSpan_add_le K m (α - (d : E)) d
    rwa [sub_add_cancel] at h2

private lemma inv_pow_mul_pow_eq {k i n : ℕ} (h : k + i = n) {γ : E} (hγ0 : γ ≠ 0) :
    (γ ^ n)⁻¹ * γ ^ i = γ⁻¹ ^ k := by
  apply mul_left_cancel₀ (pow_ne_zero n hγ0)
  rw [mul_inv_cancel_left₀ (pow_ne_zero n hγ0), ← h, pow_add, mul_right_comm, ← mul_pow,
    mul_inv_cancel₀ hγ0, one_pow, one_mul]

private lemma smulSubspace_inv_pow_powSpan (K : IntermediateField B E) {m : ℕ} (hm : 1 ≤ m)
    {γ : E} (hγ0 : γ ≠ 0) :
    smulSubspace ((γ ^ (m - 1))⁻¹) (powSpan K m γ) = powSpan K m γ⁻¹ := by
  dsimp only [powSpan]
  rw [smulSubspace_span]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨m - 1 - i.1, by omega⟩, (inv_pow_mul_pow_eq (Nat.sub_add_cancel (by omega)) hγ0).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨γ ^ (m - 1 - j.1), ⟨⟨m - 1 - j.1, by omega⟩, rfl⟩,
      inv_pow_mul_pow_eq (by omega) hγ0⟩

private lemma inv_pow_mul_mem_powSpan_inv (K : IntermediateField B E) {u : ℕ} (hu : 1 ≤ u)
    {γ : E} (hγ0 : γ ≠ 0) {w : E} (hw : γ * w ∈ powSpan K (u + 1) γ) :
    (γ ^ (u - 1))⁻¹ * w ∈ powSpan K (u + 1) γ⁻¹ := by
  rw [← smulSubspace_inv_pow_powSpan K (by omega : 1 ≤ u + 1) hγ0, Nat.add_sub_cancel]
  refine mem_smulSubspace.mpr ⟨γ * w, hw, ?_⟩
  have hpow : γ ^ u = γ ^ (u - 1) * γ := by
    rw [← pow_succ, Nat.sub_add_cancel hu]
  rw [hpow, mul_inv_rev, mul_comm γ⁻¹, mul_assoc, inv_mul_cancel_left₀ hγ0]

private lemma step_two_typeTwo_of_quadratic [FiniteDimensional B E] {K : IntermediateField B E}
    (hK : Module.finrank B K = 2) {U : Submodule K E} {u : ℕ} (hu_pos : 1 ≤ u)
    (hu : Module.finrank K U = u) {v : E} (hv : v ∉ U) {S : Submodule B E}
    (hS : S = U.restrictScalars B ⊔ Submodule.span B ({v} : Set E))
    (hS_dim : Module.finrank B S = 2 * u + 1)
    (hspec : cyclicInterSpectrum S = Set.Icc 0 (2 * u + 1)) :
    ∃ (c lam : E), c ≠ 0 ∧ lam ∉ K ∧
      2 * u < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E)) ∧
      S = smulSubspace c
        ((Submodule.span K (Set.range (fun i : Fin u ↦ lam ^ (i : ℕ)))).restrictScalars B ⊔
          Submodule.span B ({lam ^ u} : Set E)) := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite B K E
  have hmem_top : 2 * (u - 1) + 1 ∈ cyclicInterSpectrum S := by
    rw [hspec]; exact ⟨by omega, by omega⟩
  rcases mem_cyclicInterSpectrum.mp hmem_top with ⟨α, hα0, hαdim⟩
  have hkα : Module.finrank K ↥(U ⊓ smulSubspace α U) = u - 1 :=
    (odd_sandwich_forces_case_one hK U hu hv hS hα0 hαdim).1
  have hαK_bot : α ∉ (⊥ : IntermediateField K E) := by
    intro hbot
    rw [smulSubspace_eq_self_of_mem_bot hbot hα0 U, inf_idem, hu] at hkα; omega
  have hαK : α ∉ K := fun h ↦ hαK_bot (IntermediateField.mem_bot.mpr ⟨⟨α, h⟩, rfl⟩)
  -- Express `U = smulSubspace c₀ (powSpan K u α)` uniformly for `u = 1` and `u ≥ 2`.
  obtain ⟨c₀, hc₀, hU_c₀⟩ : ∃ c₀ : E, c₀ ≠ 0 ∧ U = smulSubspace c₀ (powSpan K u α) := by
    rcases eq_or_lt_of_le hu_pos with hu1 | hu2
    · have hU_ne : U ≠ ⊥ := by intro h0; rw [h0, finrank_bot] at hu; omega
      obtain ⟨c₀, hc₀U, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      refine ⟨c₀, hc₀0, ?_⟩
      have hspan1 : smulSubspace c₀ (powSpan K u α) = Submodule.span K ({c₀} : Set E) := by
        dsimp only [powSpan]; rw [← hu1, smulSubspace_span]; congr 1; ext x; simp
      rw [hspan1]
      exact (Submodule.eq_of_le_of_finrank_eq
        (by rw [Submodule.span_singleton_le_iff_mem]; exact hc₀U)
        ((finrank_span_singleton hc₀0).trans (hu1.trans hu.symm))).symm
    · have hbot := descChain_U_eq_bot_of_ge_two hK hu2 hu hv hS hS_dim hspec hα0 hαK_bot hkα
      exact descChain_eq_bot_structure hα0 hu_pos hu hkα hbot
  -- Rescale `S` by `c₀⁻¹` so `U₁ = powSpan K u α`.
  set U₁ : Submodule K E := powSpan K u α
  set w : E := c₀⁻¹ * v
  set S₁ : Submodule B E := smulSubspace c₀⁻¹ S
  have hw_notU₁ : w ∉ U₁ := by
    intro hwU₁
    have hvU : v ∈ U := by
      rw [hU_c₀]; exact mem_smulSubspace.mpr ⟨w, hwU₁, mul_inv_cancel_left₀ hc₀ v⟩
    exact hv hvU
  have hS₁_eq : S₁ = U₁.restrictScalars B ⊔ Submodule.span B ({w} : Set E) := by
    dsimp only [S₁, w]
    rw [hS, smulSubspace_sup, hU_c₀, ← restrictScalars_smulSubspace,
      smulSubspace_inv_smulSubspace hc₀, smulSubspace_span, Set.image_singleton]
  have hU₁_inf_dim : Module.finrank K ↥(U₁ ⊓ smulSubspace α U₁) = u - 1 := by
    have heq : smulSubspace c₀ (U₁ ⊓ smulSubspace α U₁) = U ⊓ smulSubspace α U := by
      rw [smulSubspace_inf_of_ne_zero hc₀, smulSubspace_comm c₀ α, ← hU_c₀]
    rw [← finrank_smulSubspace_of_ne_zero hc₀, heq, hkα]
  have hS₁_inf_dim : Module.finrank B ↥(S₁ ⊓ smulSubspace α S₁) = 2 * (u - 1) + 1 := by
    have heq : S₁ ⊓ smulSubspace α S₁ = smulSubspace c₀⁻¹ (S ⊓ smulSubspace α S) := by
      dsimp only [S₁]; rw [smulSubspace_inf_of_ne_zero (inv_ne_zero hc₀), smulSubspace_comm]
    rw [heq, finrank_smulSubspace_of_ne_zero (inv_ne_zero hc₀), hαdim]
  -- Pick `z ∈ (S₁ ⊓ smulSubspace α S₁) \ (U₁ ⊓ smulSubspace α U₁)`.
  obtain ⟨z, hzS₁, hz_notU₁⟩ :
      ∃ z ∈ S₁ ⊓ smulSubspace α S₁, z ∉ (U₁ ⊓ smulSubspace α U₁).restrictScalars B := by
    by_contra! hall
    have hle := Submodule.finrank_mono hall
    rw [hS₁_inf_dim, finrank_restrictScalars_eq, hK, hU₁_inf_dim] at hle; omega
  rcases Submodule.mem_sup.mp (hS₁_eq ▸ hzS₁.1) with ⟨u_a, hu_a, aw, haw, hza⟩
  rcases Submodule.mem_span_singleton.mp haw with ⟨a, rfl⟩
  rcases mem_smulSubspace.mp hzS₁.2 with ⟨z', hz'S₁, hαz'⟩
  rcases Submodule.mem_sup.mp (hS₁_eq ▸ hz'S₁) with ⟨u_b, hu_b, bw, hbw, hzb⟩
  rcases Submodule.mem_span_singleton.mp hbw with ⟨b, rfl⟩
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0; rcases h0 with ⟨rfl, rfl⟩
    simp only [zero_smul, add_zero] at hza hzb
    exact hz_notU₁ ⟨hza ▸ hu_a, mem_smulSubspace.mpr ⟨u_b, hu_b, hzb ▸ hαz'⟩⟩
  -- Unify all `(a, b) ≠ (0, 0)` cases into `∃ c₁ lam, c₁ ≠ 0 ∧ lam ∉ K` with
  -- `smulSubspace c₁ U₁ = powSpan K u lam` and `c₁ * w ∈ powSpan K (u + 1) lam`.
  obtain ⟨c₁, lam, hc₁0, hlamK, hU₁_lam, hw_lam⟩ :
      ∃ (c₁ lam : E), c₁ ≠ 0 ∧ lam ∉ K ∧
        smulSubspace c₁ U₁ = powSpan K u lam ∧ c₁ * w ∈ powSpan K (u + 1) lam := by
    by_cases hb0 : b = 0
    · have ha0 : a ≠ 0 := hab_ne.resolve_right (not_not.mpr hb0)
      subst hb0
      simp only [zero_smul, add_zero] at hzb
      refine ⟨1, α, one_ne_zero, hαK, smulSubspace_one U₁, ?_⟩
      rw [one_mul, ← powSpan_sup_smulSubspace K hu_pos α]
      have hw_eq : w = a⁻¹ • (α * u_b - u_a) := by
        have haE : algebraMap B E a ≠ 0 := (map_ne_zero (algebraMap B E)).mpr ha0
        have hza' : u_a + algebraMap B E a * w = z := by rw [← Algebra.smul_def]; exact hza
        rw [Algebra.smul_def, map_inv₀]
        apply mul_left_cancel₀ haE
        rw [mul_inv_cancel_left₀ haE]
        linear_combination hza' - hαz' - α * hzb
      rw [hw_eq]
      exact (powSpan K u α ⊔ smulSubspace α (powSpan K u α)).restrictScalars B |>.smul_mem a⁻¹
        (sub_mem (Submodule.mem_sup_right (mem_smulSubspace.mpr ⟨u_b, hu_b, rfl⟩))
          (Submodule.mem_sup_left hu_a))
    · by_cases ha0 : a = 0
      · subst ha0
        simp only [zero_smul, add_zero] at hza
        have hαw_mem : α * w ∈ powSpan K (u + 1) α := by
          rw [← powSpan_sup_smulSubspace K hu_pos α]
          have hαw_eq : α * w = b⁻¹ • (u_a - α * u_b) := by
            have hbE : algebraMap B E b ≠ 0 := (map_ne_zero (algebraMap B E)).mpr hb0
            have hzb' : u_b + algebraMap B E b * w = z' := by rw [← Algebra.smul_def]; exact hzb
            rw [Algebra.smul_def, map_inv₀]
            apply mul_left_cancel₀ hbE
            rw [mul_inv_cancel_left₀ hbE]
            linear_combination α * hzb' + hαz' - hza
          rw [hαw_eq]
          exact (powSpan K u α ⊔ smulSubspace α (powSpan K u α)).restrictScalars B |>.smul_mem b⁻¹
            (sub_mem (Submodule.mem_sup_left hu_a)
              (Submodule.mem_sup_right (mem_smulSubspace.mpr ⟨u_b, hu_b, rfl⟩)))
        refine ⟨(α ^ (u - 1))⁻¹, α⁻¹, inv_ne_zero (pow_ne_zero _ hα0),
          fun h ↦ hαK (inv_inv α ▸ K.inv_mem h), smulSubspace_inv_pow_powSpan K hu_pos hα0,
          inv_pow_mul_mem_powSpan_inv K hu_pos hα0 hαw_mem⟩
      · let dK : K := algebraMap B K (a * b⁻¹)
        set γ : E := α - (dK : E)
        have hγK : γ ∉ K := fun h ↦ hαK (by simpa [γ] using K.add_mem h dK.2)
        have hγ0 : γ ≠ 0 := by rintro h0; exact hγK (h0 ▸ K.zero_mem)
        have hU₁_γ : U₁ = powSpan K u γ := (powSpan_sub_eq K u α dK).symm
        have hγw_mem : γ * w ∈ powSpan K (u + 1) γ := by
          rw [powSpan_sub_eq K (u + 1) α dK, ← powSpan_sup_smulSubspace K hu_pos α]
          have hγw_eq : γ * w = b⁻¹ • (u_a - α * u_b) := by
            have hbE : algebraMap B E b ≠ 0 := (map_ne_zero (algebraMap B E)).mpr hb0
            have hza' : u_a + algebraMap B E a * w = z := by rw [← Algebra.smul_def]; exact hza
            have hzb' : u_b + algebraMap B E b * w = z' := by rw [← Algebra.smul_def]; exact hzb
            have hbd : algebraMap B E b * (dK : E) = algebraMap B E a := by
              change algebraMap B E b * algebraMap B E (a * b⁻¹) = _
              rw [map_mul, map_inv₀, mul_comm (algebraMap B E a), mul_inv_cancel_left₀ hbE]
            change (α - (dK : E)) * w = _
            rw [Algebra.smul_def, map_inv₀]
            apply mul_left_cancel₀ hbE
            rw [mul_inv_cancel_left₀ hbE]
            linear_combination α * hzb' + hαz' - hza' - w * hbd
          rw [hγw_eq]
          exact (powSpan K u α ⊔ smulSubspace α (powSpan K u α)).restrictScalars B |>.smul_mem b⁻¹
            (sub_mem (Submodule.mem_sup_left hu_a)
              (Submodule.mem_sup_right (mem_smulSubspace.mpr ⟨u_b, hu_b, rfl⟩)))
        refine ⟨(γ ^ (u - 1))⁻¹, γ⁻¹, inv_ne_zero (pow_ne_zero _ hγ0),
          fun h ↦ hγK (inv_inv γ ▸ K.inv_mem h),
          hU₁_γ ▸ smulSubspace_inv_pow_powSpan K hu_pos hγ0,
          inv_pow_mul_mem_powSpan_inv K hu_pos hγ0 hγw_mem⟩
  -- Decompose `c₁ * w ∈ powSpan K (u + 1) lam = powSpan K u lam ⊔ span_K {lam ^ u}`.
  have hc₁w_not : c₁ * w ∉ powSpan K u lam := by
    intro hmem
    rw [← hU₁_lam] at hmem
    rcases mem_smulSubspace.mp hmem with ⟨w', hw', hw'_eq⟩
    exact hw_notU₁ (mul_left_cancel₀ hc₁0 hw'_eq ▸ hw')
  have hpow_succ_split :
      powSpan K (u + 1) lam = powSpan K u lam ⊔ Submodule.span K ({lam ^ u} : Set E) := by
    dsimp only [powSpan]
    rw [← Submodule.span_union]; congr 1; ext x; simp only [Set.mem_range, Set.mem_union,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
    · by_cases hlt : k.1 < u
      · exact Or.inl ⟨⟨k.1, hlt⟩, hk⟩
      · have hku : k.1 = u := by omega
        exact Or.inr (hk.symm.trans (by rw [hku]))
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨⟨i.1, by omega⟩, rfl⟩
      · exact ⟨Fin.last u, rfl⟩
  rw [hpow_succ_split] at hw_lam
  rcases Submodule.mem_sup.mp hw_lam with ⟨u₀, hu₀, κl, hκl, hw_split⟩
  rcases Submodule.mem_span_singleton.mp hκl with ⟨κ, rfl⟩
  have hκ0 : κ ≠ 0 := by
    rintro rfl; simp only [zero_smul, add_zero] at hw_split; exact hc₁w_not (hw_split ▸ hu₀)
  have hκE0 : (κ : E) ≠ 0 := Subtype.coe_ne_coe.mpr hκ0
  set P_lam : Submodule K E := powSpan K u lam
  have hPlam_κ : smulSubspace (κ : E)⁻¹ P_lam = P_lam :=
    smulSubspace_eq_self_of_mem_bot (IntermediateField.mem_bot.mpr ⟨κ⁻¹, rfl⟩)
      (inv_ne_zero hκE0) P_lam
  have hS_base_eq :
      smulSubspace ((κ : E)⁻¹ * c₁ * c₀⁻¹) S =
        P_lam.restrictScalars B ⊔ Submodule.span B ({lam ^ u} : Set E) := by
    rw [smulSubspace_mul, smulSubspace_mul]
    change smulSubspace (κ : E)⁻¹ (smulSubspace c₁ S₁) = _
    rw [hS₁_eq, smulSubspace_sup, ← restrictScalars_smulSubspace, hU₁_lam, smulSubspace_span,
      Set.image_singleton, smulSubspace_sup, ← restrictScalars_smulSubspace, hPlam_κ,
      smulSubspace_span, Set.image_singleton]
    have hw_κ : (κ : E)⁻¹ * (c₁ * w) = κ⁻¹ • u₀ + lam ^ u := by
      change (κ : E)⁻¹ * (c₁ * w) = (κ : E)⁻¹ * u₀ + lam ^ u
      have hsplitE : u₀ + (κ : E) * lam ^ u = c₁ * w := hw_split
      rw [← hsplitE, mul_add, inv_mul_cancel_left₀ hκE0]
    rw [hw_κ]
    have hu₀' : κ⁻¹ • u₀ ∈ P_lam.restrictScalars B := P_lam.smul_mem κ⁻¹ hu₀
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact add_mem (Submodule.mem_sup_left hu₀')
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    · rw [Submodule.span_singleton_le_iff_mem]
      have hmem : κ⁻¹ • u₀ + lam ^ u ∈
          P_lam.restrictScalars B ⊔ Submodule.span B ({κ⁻¹ • u₀ + lam ^ u} : Set E) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      simpa using sub_mem hmem (Submodule.mem_sup_left hu₀')
  set γ_scale : E := (κ : E)⁻¹ * c₁ * c₀⁻¹
  have hγ_scale0 : γ_scale ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hκE0) hc₁0) (inv_ne_zero hc₀)
  set S_base : Submodule B E := P_lam.restrictScalars B ⊔ Submodule.span B ({lam ^ u} : Set E)
  have hS_final : S = smulSubspace γ_scale⁻¹ S_base := by
    rw [← hS_base_eq, smulSubspace_inv_smulSubspace hγ_scale0]
  -- Prove `2 * u < [K(lam) : K]` via `two_mul_finrank_le_add_one_of_le_intermediateField`.
  have hdeg_lam : 2 * u < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E)) := by
    set M_K : IntermediateField K E := IntermediateField.adjoin K ({lam} : Set E)
    let M_B : IntermediateField B E := M_K.restrictScalars B
    have hMB_dim : Module.finrank B M_B = 2 * Module.finrank K M_K := by
      change Module.finrank B ↥M_K = _
      rw [← hK, (Module.finrank_mul_finrank B K ↥M_K).symm]
    have hSbase_le : S_base ≤ M_B.toSubalgebra.toSubmodule := by
      have hlamM : lam ∈ M_K :=
        IntermediateField.subset_adjoin K ({lam} : Set E) (Set.mem_singleton lam)
      refine sup_le ?_ ?_
      · intro x hx
        have hP_le : P_lam ≤ M_K.toSubalgebra.toSubmodule := by
          dsimp only [P_lam, powSpan]
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact pow_mem hlamM (i : ℕ)
        exact hP_le hx
      · rw [Submodule.span_singleton_le_iff_mem]; exact pow_mem hlamM u
    have h1_mem : 1 ∈ cyclicInterSpectrum S_base := by
      rw [← hS_base_eq, cyclicInterSpectrum_smulSubspace hγ_scale0, hspec]
      exact ⟨by omega, by omega⟩
    have hSbase_dim : Module.finrank B S_base = 2 * u + 1 := by
      rw [← hS_base_eq, finrank_smulSubspace_of_ne_zero hγ_scale0, hS_dim]
    have hbound := two_mul_finrank_le_add_one_of_le_intermediateField hSbase_le h1_mem
    rw [hSbase_dim, hMB_dim] at hbound; omega
  exact ⟨γ_scale⁻¹, lam, inv_ne_zero hγ_scale0, hlamK, hdeg_lam, hS_final⟩

end StepTwo

/-! ### 4. Complete Necessary and Sufficient Classification Theorem -/

section MainClassification

/-- Complete classification of full-intersection-spectrum subspaces of finite field extensions
(Castello–Polverino–Zullo, *J. Combin. Theory Ser. A* **212** (2025), 106005, Theorem 1.2):
for an extension `E / F` with `E` finite, `1 ≤ ℓ`, `2 * ℓ ≤ Module.finrank F E`, and an
`F`-subspace `S : Submodule F E` with `Module.finrank F S = ℓ`, the cyclic intersection spectrum
`cyclicInterSpectrum S` equals `Set.Icc 0 ℓ` if and only if `S` belongs either to the scaled cyclic
power-span family over `F` (Type 1) or, when `Module.finrank F E` is even and `ℓ = 2 * l + 1` is
odd, to the scaled hybrid quadratic-power family over a quadratic intermediate field `K` of `E / F`
(Type 2). -/
theorem cyclicInterSpectrum_eq_Icc_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {S : Submodule F E} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h2ℓ : 2 * ℓ ≤ Module.finrank F E) (hS_dim : Module.finrank F S = ℓ) :
    cyclicInterSpectrum S = Set.Icc 0 ℓ ↔
      (∃ (c lam : E), c ≠ 0 ∧ lam ∉ (⊥ : IntermediateField F E) ∧
        (Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) < Module.finrank F E →
          2 * ℓ ≤ Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) + 1) ∧
        S = smulSubspace c (Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ))))) ∨
      (Even (Module.finrank F E) ∧ ∃ (l : ℕ) (K : IntermediateField F E) (c lam : E),
        ℓ = 2 * l + 1 ∧ Module.finrank F K = 2 ∧ c ≠ 0 ∧ lam ∉ K ∧
        2 * l < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E)) ∧
        S = smulSubspace c
          ((Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
            Submodule.span F {lam ^ l})) := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  refine ⟨fun hspec ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hℓ with hℓ1 | hℓ2
    · -- Base dimension `ℓ = 1`
      subst hℓ1
      have hS_ne : S ≠ ⊥ := by intro h0; rw [h0, finrank_bot] at hS_dim; omega
      obtain ⟨c, hcS, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
      have hnot_bot_top : (⊥ : IntermediateField F E) ≠ ⊤ := by
        intro heq
        have hd1 : Module.finrank F E = 1 := by
          rw [← (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv.finrank_eq, ← heq,
            IntermediateField.finrank_bot]
        omega
      obtain ⟨lam, hlam_not⟩ : ∃ lam : E, lam ∉ (⊥ : IntermediateField F E) := by
        by_contra! hall
        exact hnot_bot_top (le_antisymm le_top fun x _ ↦ hall x)
      have hd_ge2 : 2 ≤ Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) :=
        two_le_finrank_of_notMem_bot
          (IntermediateField.subset_adjoin F ({lam} : Set E) (Set.mem_singleton lam)) hlam_not
      refine Or.inl ⟨c, lam, hc0, hlam_not, fun _ ↦ by omega, ?_⟩
      have hspan1 :
          smulSubspace c (Submodule.span F (Set.range (fun i : Fin 1 ↦ lam ^ (i : ℕ)))) =
            Submodule.span F ({c} : Set E) := by
        rw [smulSubspace_span]; congr 1; ext x; simp
      rw [hspan1]
      exact (Submodule.eq_of_le_of_finrank_eq
        (by rw [Submodule.span_singleton_le_iff_mem]; exact hcS)
        ((finrank_span_singleton hc0).trans hS_dim.symm)).symm
    · -- Dimension `ℓ ≥ 2`
      have hm_mem : ℓ - 1 ∈ cyclicInterSpectrum S := by rw [hspec]; exact ⟨by omega, by omega⟩
      rcases mem_cyclicInterSpectrum.mp hm_mem with ⟨μ, hμ0, hμdim⟩
      have hμ_notF : μ ∉ (⊥ : IntermediateField F E) := by
        intro hbot
        rw [smulSubspace_eq_self_of_mem_bot hbot hμ0 S, inf_idem, hS_dim] at hμdim; omega
      by_cases hchain : descChain μ S ℓ = ⊥
      · -- Vanishing chain -> Type 1
        obtain ⟨c, hc0, hS_eq⟩ := descChain_eq_bot_structure hμ0 hℓ hS_dim hμdim hchain
        refine Or.inl ⟨c, μ, hc0, hμ_notF, fun _ ↦ ?_, hS_eq⟩
        set S₀ := Submodule.span F (Set.range (fun i : Fin ℓ ↦ μ ^ (i : ℕ)))
        have hS₀_le :
            S₀ ≤ (IntermediateField.adjoin F ({μ} : Set E)).toSubalgebra.toSubmodule := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          exact pow_mem (IntermediateField.subset_adjoin F ({μ} : Set E) (Set.mem_singleton μ))
            (i : ℕ)
        have hS₀_eq : S₀ = smulSubspace c⁻¹ S := by
          rw [hS_eq, smulSubspace_inv_smulSubspace hc0]
        have hS₀_dim : Module.finrank F S₀ = ℓ := by
          rw [hS₀_eq, finrank_smulSubspace_of_ne_zero (inv_ne_zero hc0), hS_dim]
        have h1_mem : 1 ∈ cyclicInterSpectrum S₀ := by
          rw [hS₀_eq, cyclicInterSpectrum_smulSubspace (inv_ne_zero hc0), hspec]
          exact ⟨by omega, by omega⟩
        have hb := two_mul_finrank_le_add_one_of_le_intermediateField hS₀_le h1_mem
        rwa [hS₀_dim] at hb
      · -- Non-vanishing chain -> Step 1 + Step 2 -> Type 2
        set K := IntermediateField.adjoin F ({μ} : Set E)
        have hstep1 :=
          step_one_quadratic_of_descChain_ne_bot hℓ2 hS_dim hspec hμ0 hμ_notF hμdim hchain
        dsimp only at hstep1
        obtain ⟨hK_dim, U, v, hu_pos, hℓ_odd, hv_notU, hS_eq, -⟩ := hstep1
        obtain ⟨u, hu_eq⟩ : ∃ u, Module.finrank K U = u := ⟨_, rfl⟩
        rw [hu_eq] at hu_pos hℓ_odd
        have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite F K E
        have hEven : Even (Module.finrank F E) :=
          ⟨Module.finrank K E, by rw [← two_mul, ← hK_dim, Module.finrank_mul_finrank F K E]⟩
        obtain ⟨c, lam, hc0, hlamK, hdeg, hS_type2⟩ :=
          step_two_typeTwo_of_quadratic hK_dim hu_pos hu_eq hv_notU hS_eq
            (hS_dim.trans hℓ_odd) (hℓ_odd ▸ hspec)
        exact Or.inr ⟨hEven, u, K, c, lam, hℓ_odd, hK_dim, hc0, hlamK, hdeg, hS_type2⟩
  · rintro (⟨c, lam, hc0, hlam, hdeg, hS_eq⟩ |
      ⟨-, l, K, c, lam, rfl, hK_dim, hc0, hlamK, hdeg, hS_eq⟩)
    · exact (cyclicInterSpectrum_eq_Icc_of_typeOne hℓ h2ℓ hc0 hlam hS_eq hdeg).2
    · exact (cyclicInterSpectrum_eq_Icc_of_typeTwo h2ℓ hc0 hK_dim hlamK hdeg hS_eq).2

end MainClassification

end Papers.arxiv_2512_13162
