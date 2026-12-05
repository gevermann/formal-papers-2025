module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.D4Incidence

import PaperLib.LinearAlgebra.Projectivization.Subspace

/-!
# The $D_4$ Configuration: Kettinger's Case Analysis and Invariance of Quadruple Points

Middle part of Section 3 of Kettinger (arXiv:2511.05454) over arbitrary fields $K$ under standard
Lean axioms:

* Kettinger's Case 1 and Case 2 combinatorial lemmas over $(\mathbb{Z}/2\mathbb{Z})^2$.
* Proof that every projective line projection `lineProjHom` and every groupoid morphism in the
  $D_4$ configuration groupoid maps the $3$ quadruple points of its source line bijectively onto
  the $3$ quadruple points of its target line.
* Characterization of the $3$ quadruple points on `L_0` and `L_1` as `{0, 1, ∞}` in
  $\mathbb{P}^1_K$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### Kettinger's Case 1 and Case 2 Proof -/

section KettingerProof

private lemma z2_add_self : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
private lemma z2_add_eq_zero_iff : ∀ x y : ZMod 2 × ZMod 2, x + y = 0 ↔ x = y := by decide
private lemma z2_exhaust_four : ∀ a b c x : ZMod 2 × ZMod 2,
    a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c ∨ x = a + b + c := by decide
private lemma z2_two_complement (a b c x : ZMod 2 × ZMod 2)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    x = c ∨ x = c + a + b := by
  rcases z2_exhaust_four a b c x hab hca.symm hcb.symm with rfl | rfl | rfl | rfl
  · exact absurd rfl hxa
  · exact absurd rfl hxb
  · exact Or.inl rfl
  · exact Or.inr (by abel)

private lemma z2_two_nsmul (x : ZMod 2 × ZMod 2) : 2 • x = 0 := by
  rw [two_nsmul, z2_add_self]

private lemma z2_eq_add_of_sum_zero {a b c : ZMod 2 × ZMod 2} (h : a + b + c = 0) :
    a = b + c := by
  rw [← add_zero a, ← z2_add_self (b + c), ← add_assoc, add_comm a (b + c), add_assoc,
    ← add_assoc a b c, h, add_zero]

private lemma fin3_sum_perm {G : Type*} [AddCommMonoid G] (v : Fin 3 → G)
    (hv : v 0 + v 1 + v 2 = 0) {t₀ t₁ t₂ : Fin 3} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂)
    (h12 : t₁ ≠ t₂) : v t₀ + v t₁ + v t₂ = 0 := by
  have hperm : v t₀ + v t₁ + v t₂ = v 0 + v 1 + v 2 := by
    fin_cases t₀ <;> fin_cases t₁ <;> fin_cases t₂ <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | ac_rfl
  exact hperm.trans hv

private lemma fin3_other_two (t₀ : Fin 3) :
    ∃ t₁ t₂ : Fin 3, t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₁ ≠ t₂ := by
  fin_cases t₀
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- Kettinger's Case 1 over $(\mathbb{Z}/2\mathbb{Z})^2$ (`main.tex` L470–472): when domain `f` and
codomain `h` are disjoint and `g` is disjoint from both, for any tag `t₀` and remaining tags
`t₁, t₂`, either `f t₀ + g t₁ + h t₂ = 0` or `f t₀ + g t₂ + h t₁ = 0`. -/
theorem d4_kettinger_case1 {f g h : Fin 3 → ZMod 2 × ZMod 2}
    (hg : g 0 + g 1 + g 2 = 0) (hh : h 0 + h 1 + h 2 = 0)
    (hfg : ∀ t, f t ≠ g t) (hgh : ∀ t, g t ≠ h t) (hfh : ∀ t, f t ≠ h t)
    {t₀ t₁ t₂ : Fin 3} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) :
    f t₀ + g t₁ + h t₂ = 0 ∨ f t₀ + g t₂ + h t₁ = 0 := by
  have hgt : g t₀ + g t₁ + g t₂ = 0 := fin3_sum_perm g hg h01 h02 h12
  have hht : h t₀ + h t₁ + h t₂ = 0 := fin3_sum_perm h hh h01 h02 h12
  let s := f t₀ + g t₁ + h t₁
  have hs1 : s ≠ f t₀ := by
    intro hs
    have hsum : f t₀ + (g t₁ + h t₁) = f t₀ + 0 := by
      rw [add_zero, ← add_assoc]
      exact hs
    exact hgh t₁ ((z2_add_eq_zero_iff _ _).mp (add_left_cancel hsum))
  have hs2 : s ≠ f t₀ + g t₀ + h t₀ := by
    intro hs
    have hgh10 : g t₁ + h t₁ = g t₀ + h t₀ := by
      have : f t₀ + (g t₁ + h t₁) = f t₀ + (g t₀ + h t₀) := by
        calc f t₀ + (g t₁ + h t₁) = s := by simp only [s, add_assoc]
          _ = f t₀ + g t₀ + h t₀ := hs
          _ = f t₀ + (g t₀ + h t₀) := add_assoc _ _ _
      exact add_left_cancel this
    have hgt2 : g t₂ = g t₀ + g t₁ := by
      rw [← zero_add (g t₂), ← z2_add_self (g t₀ + g t₁), add_assoc, hgt, add_zero]
    have hht2 : h t₂ = h t₀ + h t₁ := by
      rw [← zero_add (h t₂), ← z2_add_self (h t₀ + h t₁), add_assoc, hht, add_zero]
    have hg2 : g t₂ = h t₂ := by
      rw [hgt2, hht2]
      calc g t₀ + g t₁ = g t₀ + (g t₁ + h t₁) + h t₁ := by
              rw [add_assoc, add_assoc (g t₁), z2_add_self, add_zero]
        _ = g t₀ + (g t₀ + h t₀) + h t₁ := by rw [hgh10]
        _ = h t₀ + h t₁ := by rw [← add_assoc, z2_add_self, zero_add]
    exact hgh t₂ hg2
  rcases z2_exhaust_four (f t₀) (g t₀) (h t₀) s (hfg t₀) (hfh t₀) (hgh t₀) with
    hsf | hsg | hsh | hs3
  · exact absurd hsf hs1
  · right
    have hg2 : g t₂ = g t₀ + g t₁ := by
      rw [← zero_add (g t₂), ← z2_add_self (g t₀ + g t₁), add_assoc, hgt, add_zero]
    calc f t₀ + g t₂ + h t₁ = f t₀ + (g t₀ + g t₁) + h t₁ := by rw [hg2]
      _ = (f t₀ + g t₁ + h t₁) + g t₀ := by abel
      _ = g t₀ + g t₀ := by rw [show f t₀ + g t₁ + h t₁ = s from rfl, hsg]
      _ = 0 := z2_add_self _
  · left
    have hh2 : h t₂ = h t₀ + h t₁ := by
      rw [← zero_add (h t₂), ← z2_add_self (h t₀ + h t₁), add_assoc, hht, add_zero]
    calc f t₀ + g t₁ + h t₂ = f t₀ + g t₁ + (h t₀ + h t₁) := by rw [hh2]
      _ = (f t₀ + g t₁ + h t₁) + h t₀ := by abel
      _ = h t₀ + h t₀ := by rw [show f t₀ + g t₁ + h t₁ = s from rfl, hsh]
      _ = 0 := z2_add_self _
  · exact absurd hs3 hs2

/-- Kettinger's Case 2 over $(\mathbb{Z}/2\mathbb{Z})^2$ (`main.tex` L476–496): when distinct
`f` and `h` agree at tag `t₀`, and `g` is disjoint from both, then for the other two tags
`t₁, t₂`, we have `f t₁ + g t₀ + h t₂ = 0` and `f t₂ + g t₀ + h t₁ = 0`. -/
theorem d4_kettinger_case2 {f g h : Fin 3 → ZMod 2 × ZMod 2}
    (hf : f 0 + f 1 + f 2 = 0) (hg : g 0 + g 1 + g 2 = 0) (hh : h 0 + h 1 + h 2 = 0)
    (hfg : ∀ t, f t ≠ g t) (hgh : ∀ t, g t ≠ h t) (hfh : f ≠ h)
    {t₀ t₁ t₂ : Fin 3} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    (heq : f t₀ = h t₀) :
    f t₁ + g t₀ + h t₂ = 0 ∧ f t₂ + g t₀ + h t₁ = 0 := by
  have hft : f t₀ + f t₁ + f t₂ = 0 := fin3_sum_perm f hf h01 h02 h12
  have hgt : g t₀ + g t₁ + g t₂ = 0 := fin3_sum_perm g hg h01 h02 h12
  have hht : h t₀ + h t₁ + h t₂ = 0 := fin3_sum_perm h hh h01 h02 h12
  have hfh2 : f t₂ ≠ h t₂ := by
    intro h2
    apply hfh
    funext t
    have h1 : f t₁ = h t₁ := by
      have hff : f t₁ = f t₀ + f t₂ := z2_eq_add_of_sum_zero (by rw [← hft]; abel)
      have hhh : h t₁ = h t₀ + h t₂ := z2_eq_add_of_sum_zero (by rw [← hht]; abel)
      rw [hff, hhh, heq, h2]
    fin_cases t <;> fin_cases t₀ <;> fin_cases t₁ <;> fin_cases t₂ <;>
      simp_all only [ne_eq, not_true_eq_false]
  let c := f t₁ + h t₂ + g t₁
  have hc1 : c ≠ f t₂ := by
    intro hc
    have hf0 : f t₀ = f t₁ + f t₂ := z2_eq_add_of_sum_zero hft
    have hh1 : h t₁ = h t₀ + h t₂ := z2_eq_add_of_sum_zero (by rw [← hht]; abel)
    have hsum : g t₁ + h t₁ = 0 := by
      calc g t₁ + h t₁ = g t₁ + (f t₀ + h t₂) := by rw [hh1, heq]
        _ = g t₁ + (f t₁ + f t₂ + h t₂) := by rw [hf0]
        _ = (f t₁ + h t₂ + g t₁) + f t₂ := by abel
        _ = c + f t₂ := rfl
        _ = 0 := (z2_add_eq_zero_iff _ _).mpr hc
    exact hgh t₁ ((z2_add_eq_zero_iff _ _).mp hsum)
  have hc2 : c ≠ h t₂ := by
    intro hc
    have hsum : f t₁ + g t₁ = 0 := by
      calc f t₁ + g t₁ = (f t₁ + g t₁) + (h t₂ + h t₂) := by rw [z2_add_self, add_zero]
        _ = (f t₁ + h t₂ + g t₁) + h t₂ := by abel
        _ = c + h t₂ := rfl
        _ = 0 := (z2_add_eq_zero_iff _ _).mpr hc
    exact hfg t₁ ((z2_add_eq_zero_iff _ _).mp hsum)
  have hc_or : g t₂ = c ∨ g t₂ = c + f t₂ + h t₂ :=
    z2_two_complement (f t₂) (h t₂) c (g t₂) hfh2 hc1 hc2 (hfg t₂).symm (hgh t₂)
  have hg2_eq : g t₂ = c := by
    refine hc_or.resolve_right fun hbad ↦ hfg t₀ ?_
    have hf0 : f t₀ = f t₁ + f t₂ := z2_eq_add_of_sum_zero hft
    have hg0 : g t₀ = g t₁ + g t₂ := z2_eq_add_of_sum_zero hgt
    symm
    calc g t₀ = g t₁ + g t₂ := hg0
      _ = g t₁ + (c + f t₂ + h t₂) := by rw [hbad]
      _ = (f t₁ + f t₂) + ((g t₁ + g t₁) + (h t₂ + h t₂)) := by simp only [c]; abel
      _ = f t₀ := by rw [z2_add_self, z2_add_self, add_zero, add_zero, hf0]
  have heq1 : f t₁ + g t₀ + h t₂ = 0 := by
    have hg0 : g t₀ = g t₁ + g t₂ := z2_eq_add_of_sum_zero hgt
    calc f t₁ + g t₀ + h t₂ = f t₁ + (g t₁ + c) + h t₂ := by rw [hg0, hg2_eq]
      _ = 2 • f t₁ + 2 • g t₁ + 2 • h t₂ := by simp only [c]; abel
      _ = 0 := by rw [z2_two_nsmul, z2_two_nsmul, z2_two_nsmul, add_zero, add_zero]
  have heq2 : f t₂ + g t₀ + h t₁ = 0 := by
    calc f t₂ + g t₀ + h t₁ = (f t₂ + g t₀ + h t₁) + (f t₁ + g t₀ + h t₂) := by
            rw [heq1, add_zero]
      _ = (f t₁ + f t₂) + (h t₁ + h t₂) + (g t₀ + g t₀) := by abel
      _ = f t₀ + h t₀ + 0 := by
            rw [← z2_eq_add_of_sum_zero hft, ← z2_eq_add_of_sum_zero hht, z2_add_self]
      _ = 0 := by rw [add_zero, heq, z2_add_self]
  exact ⟨heq1, heq2⟩

/-- Ambient inclusion `ℙ K L.coe.submodule → ℙ K (Fin 4 → K)` of a projective line. -/
noncomputable abbrev d4EmbPt {K : Type*} [Field K] (L : ProjLine K) :
    ℙ K L.coe.submodule → ℙ K (Fin 4 → K) :=
  lineEmbed L

private lemma d4EmbPt_injective {K : Type*} [Field K] (L : ProjLine K) :
    Function.Injective (d4EmbPt L) :=
  lineEmbed_injective L

private lemma d4EmbPt_mem {K : Type*} [Field K] (L : ProjLine K) (P : ℙ K L.coe.submodule) :
    d4EmbPt L P ∈ L :=
  lineEmbed_mem L P

private lemma submodule_le_of_mem {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)}
    {L : ProjLine K} (hp : p ∈ L) : p.submodule ≤ L.coe.submodule := by
  rw [← Projectivization.Subspace.submodule_span_singleton]
  exact Projectivization.Subspace.submodule.monotone
    (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hp))

private lemma d4EmbPt_eq_lineEmbed {K : Type*} [Field K] (L : ProjLine K)
    (P : ℙ K L.coe.submodule) :
    d4EmbPt L P = lineEmbed L P :=
  rfl

private lemma lineProjHom_fix_of_mem {K : Type*} [Field K] {L₁ L₂ L₃ : ProjLine K}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃)
    {P₁ : ℙ K L₁.coe.submodule} {P₃ : ℙ K L₃.coe.submodule}
    (heq : d4EmbPt L₁ P₁ = d4EmbPt L₃ P₃) :
    (lineProjHom h₁₂ h₂₃).toEquiv P₁ = P₃ := by
  apply d4EmbPt_injective L₃
  rw [lineProjHom_toEquiv, d4EmbPt_eq_lineEmbed]
  symm
  rw [← lineProjEquiv_spec h₁₂ h₂₃ P₁ (d4EmbPt L₃ P₃), Projectivization.Subspace.mem_inf_iff]
  refine ⟨?_, ?_⟩
  · rw [Projectivization.mem_coe_line]; exact d4EmbPt_mem L₃ P₃
  · rw [← d4EmbPt_eq_lineEmbed L₁ P₁]
    rw [← heq, spanPlaneOfPointLine_def]
    exact (le_sup_left : Projectivization.Subspace.span {d4EmbPt L₁ P₁} ≤
        Projectivization.Subspace.span {d4EmbPt L₁ P₁} ⊔ L₂.coe)
      (Projectivization.Subspace.subset_span _ rfl)

private lemma lineProjHom_of_collinear_line {K : Type*} [Field K] {L₁ L₂ L₃ Lm : ProjLine K}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃)
    {P₁ : ℙ K L₁.coe.submodule} {P₂ : ℙ K L₂.coe.submodule} {P₃ : ℙ K L₃.coe.submodule}
    (h1m : d4EmbPt L₁ P₁ ∈ Lm) (h2m : d4EmbPt L₂ P₂ ∈ Lm) (h3m : d4EmbPt L₃ P₃ ∈ Lm) :
    (lineProjHom h₁₂ h₂₃).toEquiv P₁ = P₃ := by
  apply d4EmbPt_injective L₃
  rw [lineProjHom_toEquiv, d4EmbPt_eq_lineEmbed]
  symm
  rw [← lineProjEquiv_spec h₁₂ h₂₃ P₁ (d4EmbPt L₃ P₃), Projectivization.Subspace.mem_inf_iff]
  refine ⟨(Projectivization.mem_coe_line _ _).mpr (d4EmbPt_mem L₃ P₃), ?_⟩
  rw [← d4EmbPt_eq_lineEmbed L₁ P₁]
  have h12ne : d4EmbPt L₁ P₁ ≠ d4EmbPt L₂ P₂ := by
    intro heq
    have h1 := (Projectivization.mem_coe_line _ _).mpr (d4EmbPt_mem L₁ P₁)
    have h2 := (Projectivization.mem_coe_line _ _).mpr (heq ▸ d4EmbPt_mem L₂ P₂)
    exact (Set.eq_empty_iff_forall_notMem.mp (areSkew_iff_inter_eq_empty.mp h₁₂)
      (d4EmbPt L₁ P₁)) ⟨h1, h2⟩
  have hinf : (d4EmbPt L₁ P₁).submodule ⊓ (d4EmbPt L₂ P₂).submodule = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    by_contra hv0
    have mk1 : Projectivization.mk K v hv0 = d4EmbPt L₁ P₁ := by
      rw [← Projectivization.submodule_injective.eq_iff, Projectivization.submodule_mk]
      exact Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v _).mpr hv1)
        (by rw [finrank_span_singleton hv0, (d4EmbPt L₁ P₁).finrank_submodule])
    have mk2 : Projectivization.mk K v hv0 = d4EmbPt L₂ P₂ := by
      rw [← Projectivization.submodule_injective.eq_iff, Projectivization.submodule_mk]
      exact Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v _).mpr hv2)
        (by rw [finrank_span_singleton hv0, (d4EmbPt L₂ P₂).finrank_submodule])
    exact h12ne (mk1.symm.trans mk2)
  have hfin2 : Module.finrank K ↥((d4EmbPt L₁ P₁).submodule ⊔ (d4EmbPt L₂ P₂).submodule) = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (d4EmbPt L₁ P₁).submodule (d4EmbPt L₂ P₂).submodule
    rw [hinf, finrank_bot, add_zero, (d4EmbPt L₁ P₁).finrank_submodule,
      (d4EmbPt L₂ P₂).finrank_submodule] at hsum
    exact hsum
  have hsup_eq : (d4EmbPt L₁ P₁).submodule ⊔ (d4EmbPt L₂ P₂).submodule = Lm.coe.submodule :=
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (submodule_le_of_mem h1m) (submodule_le_of_mem h2m))
      (hfin2.trans Lm.isLine'.symm)
  have hle : (d4EmbPt L₃ P₃).submodule ≤ (spanPlaneOfPointLine (d4EmbPt L₁ P₁) L₂).submodule := by
    rw [spanPlaneOfPointLine_def, OrderIso.map_sup,
      Projectivization.Subspace.submodule_span_singleton]
    exact (submodule_le_of_mem h3m).trans
      (hsup_eq ▸ sup_le_sup_left (submodule_le_of_mem (d4EmbPt_mem L₂ P₂)) _)
  induction hq : d4EmbPt L₃ P₃ using Projectivization.ind with | h v hv =>
  rw [← Projectivization.Subspace.mem_submodule_iff]
  apply hle
  rw [hq, Projectivization.submodule_mk]
  exact Submodule.subset_span rfl

private noncomputable def d4LinePoint {K : Type*} [Field K] (i : Fin 16) (t : Fin 3) :
    ℙ K (d4Line K i).coe.submodule :=
  let v : Fin 4 → K := fun j ↦ (d4PointVec (t, d4LineLabel i t) j : K)
  have hv_mem : v ∈ (d4Line K i).coe.submodule := by
    have hp := (d4_incidence_iff K i t (d4LineLabel i t)).mpr rfl
    rw [d4Point_def, ← Projectivization.mem_coe_line,
      ← Projectivization.Subspace.mem_submodule_iff] at hp
    exact hp
  Projectivization.mk K ⟨v, hv_mem⟩ (fun h ↦
    d4PointVec_cast_ne_zero K (t, d4LineLabel i t) (congrArg Subtype.val h))

private lemma d4EmbPt_d4LinePoint {K : Type*} [Field K] (i : Fin 16) (t : Fin 3) :
    d4EmbPt (d4Line K i) (d4LinePoint i t) = d4Point K (t, d4LineLabel i t) := by
  dsimp [d4EmbPt, d4LinePoint]
  rw [lineEmbed_mk, d4Point_def]

private lemma mem_d4PointSet_iff_exists_d4LinePoint {K : Type*} [Field K] (i : Fin 16)
    (P : ℙ K (d4Line K i).coe.submodule) :
    d4EmbPt (d4Line K i) P ∈ d4PointSet K ↔ ∃ t : Fin 3, P = d4LinePoint i t := by
  constructor
  · rw [d4PointSet_def]
    rintro ⟨⟨t, g⟩, hg⟩
    have hmem : d4Point K (t, g) ∈ d4Line K i := by
      rw [hg]; exact d4EmbPt_mem (d4Line K i) P
    have hlbl : d4LineLabel i t = g := (d4_incidence_iff K i t g).mp hmem
    refine ⟨t, d4EmbPt_injective (d4Line K i) ?_⟩
    rw [d4EmbPt_d4LinePoint, hlbl, hg]
  · rintro ⟨t, rfl⟩
    rw [d4EmbPt_d4LinePoint, d4PointSet_def]
    exact ⟨_, rfl⟩

/-- Every generator `lineProjHom` between $D_4$ lines sends the $3$ quadruple points of `L_i`
onto the $3$ quadruple points of `L_k`. -/
theorem d4_lineProjHom_maps_points {K : Type*} [Field K] {i j k : Fin 16}
    (h₁₂ : AreSkew (d4Line K i) (d4Line K j)) (h₂₃ : AreSkew (d4Line K j) (d4Line K k))
    (P : ℙ K (d4Line K i).coe.submodule) (hP : d4EmbPt (d4Line K i) P ∈ d4PointSet K) :
    d4EmbPt (d4Line K k) ((lineProjHom h₁₂ h₂₃).toEquiv P) ∈ d4PointSet K := by
  obtain ⟨t₀, rfl⟩ := (mem_d4PointSet_iff_exists_d4LinePoint i P).mp hP
  have hfg := (d4_areSkew_iff K i j).mp h₁₂
  have hgh := (d4_areSkew_iff K j k).mp h₂₃
  have hgj := d4LineLabel_sum_zero j
  have hhk := d4LineLabel_sum_zero k
  by_cases hdisj : ∀ t : Fin 3, d4LineLabel i t ≠ d4LineLabel k t
  · obtain ⟨t₁, t₂, h01, h02, h12'⟩ := fin3_other_two t₀
    rcases d4_kettinger_case1 hgj hhk hfg hgh hdisj h01 h02 h12' with hsum | hsum
    · let f : Fin 3 → ZMod 2 × ZMod 2 := fun t ↦
        if t = t₀ then d4LineLabel i t₀
        else if t = t₁ then d4LineLabel j t₁ else d4LineLabel k t₂
      have hfsum : f 0 + f 1 + f 2 = 0 := by
        fin_cases t₀ <;> fin_cases t₁ <;> fin_cases t₂ <;>
          simp_all only [ne_eq, not_true_eq_false] <;>
          simpa [f, add_comm, add_left_comm, add_assoc] using hsum
      obtain ⟨m, hm⟩ := d4LineLabelEquiv.surjective ⟨f, hfsum⟩
      have hmi : d4LineLabel m t₀ = d4LineLabel i t₀ := by
        have := congrFun (congrArg Subtype.val hm) t₀
        simpa [f] using this
      have hmj : d4LineLabel m t₁ = d4LineLabel j t₁ := by
        have := congrFun (congrArg Subtype.val hm) t₁
        simpa [f, h01.symm] using this
      have hmk : d4LineLabel m t₂ = d4LineLabel k t₂ := by
        have := congrFun (congrArg Subtype.val hm) t₂
        simpa [f, h02.symm, h12'.symm] using this
      have him : d4EmbPt (d4Line K i) (d4LinePoint i t₀) ∈ d4Line K m := by
        rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmi]
      have hjm : d4EmbPt (d4Line K j) (d4LinePoint j t₁) ∈ d4Line K m := by
        rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmj]
      have hkm : d4EmbPt (d4Line K k) (d4LinePoint k t₂) ∈ d4Line K m := by
        rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmk]
      rw [lineProjHom_of_collinear_line h₁₂ h₂₃ him hjm hkm, d4EmbPt_d4LinePoint, d4PointSet_def]
      exact ⟨_, rfl⟩
    · let f : Fin 3 → ZMod 2 × ZMod 2 := fun t ↦
        if t = t₀ then d4LineLabel i t₀
        else if t = t₂ then d4LineLabel j t₂ else d4LineLabel k t₁
      have hfsum : f 0 + f 1 + f 2 = 0 := by
        fin_cases t₀ <;> fin_cases t₁ <;> fin_cases t₂ <;>
          simp_all only [ne_eq, not_true_eq_false] <;>
          simpa [f, add_comm, add_left_comm, add_assoc] using hsum
      obtain ⟨m, hm⟩ := d4LineLabelEquiv.surjective ⟨f, hfsum⟩
      have hmi : d4LineLabel m t₀ = d4LineLabel i t₀ := by
        have := congrFun (congrArg Subtype.val hm) t₀
        simpa [f] using this
      have hmj : d4LineLabel m t₂ = d4LineLabel j t₂ := by
        have := congrFun (congrArg Subtype.val hm) t₂
        simpa [f, h02.symm] using this
      have hmk : d4LineLabel m t₁ = d4LineLabel k t₁ := by
        have := congrFun (congrArg Subtype.val hm) t₁
        simpa [f, h01.symm, h12'] using this
      have him : d4EmbPt (d4Line K i) (d4LinePoint i t₀) ∈ d4Line K m := by
        rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmi]
      have hjm : d4EmbPt (d4Line K j) (d4LinePoint j t₂) ∈ d4Line K m := by
        rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmj]
      have hkm : d4EmbPt (d4Line K k) (d4LinePoint k t₁) ∈ d4Line K m := by
        rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmk]
      rw [lineProjHom_of_collinear_line h₁₂ h₂₃ him hjm hkm, d4EmbPt_d4LinePoint, d4PointSet_def]
      exact ⟨_, rfl⟩
  · push Not at hdisj
    obtain ⟨ts, hts⟩ := hdisj
    by_cases hts0 : ts = t₀
    · subst hts0
      have heq_pt : d4EmbPt (d4Line K i) (d4LinePoint i ts) =
          d4EmbPt (d4Line K k) (d4LinePoint k ts) := by
        rw [d4EmbPt_d4LinePoint, d4EmbPt_d4LinePoint, hts]
      rw [lineProjHom_fix_of_mem h₁₂ h₂₃ heq_pt, d4EmbPt_d4LinePoint, d4PointSet_def]
      exact ⟨_, rfl⟩
    · by_cases hik : i = k
      · subst hik
        rw [lineProjHom_self, ProjLineHom.id_toEquiv, Equiv.refl_apply,
          d4EmbPt_d4LinePoint, d4PointSet_def]
        exact ⟨_, rfl⟩
      · have hne_lbl : d4LineLabel i ≠ d4LineLabel k := fun h ↦ hik (d4LineLabel_injective h)
        have ⟨t₂, hts2, ht02⟩ : ∃ t₂ : Fin 3, ts ≠ t₂ ∧ t₀ ≠ t₂ := by
          fin_cases ts <;> fin_cases t₀ <;>
            simp_all only [ne_eq, not_true_eq_false]
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
        have ⟨hsum1, _⟩ :=
          d4_kettinger_case2 (d4LineLabel_sum_zero i) hgj hhk hfg hgh hne_lbl
            hts0 hts2 ht02 hts
        let f : Fin 3 → ZMod 2 × ZMod 2 := fun t ↦
          if t = t₀ then d4LineLabel i t₀
          else if t = ts then d4LineLabel j ts else d4LineLabel k t₂
        have hfsum : f 0 + f 1 + f 2 = 0 := by
          fin_cases ts <;> fin_cases t₀ <;> fin_cases t₂ <;>
            simp_all only [ne_eq, not_true_eq_false] <;>
            simpa [f, add_comm, add_left_comm, add_assoc] using hsum1
        obtain ⟨m, hm⟩ := d4LineLabelEquiv.surjective ⟨f, hfsum⟩
        have hmi : d4LineLabel m t₀ = d4LineLabel i t₀ := by
          have := congrFun (congrArg Subtype.val hm) t₀
          simpa [f] using this
        have hmj : d4LineLabel m ts = d4LineLabel j ts := by
          have := congrFun (congrArg Subtype.val hm) ts
          simpa [f, hts0] using this
        have hmk : d4LineLabel m t₂ = d4LineLabel k t₂ := by
          have := congrFun (congrArg Subtype.val hm) t₂
          simpa [f, ht02.symm, hts2.symm] using this
        have him : d4EmbPt (d4Line K i) (d4LinePoint i t₀) ∈ d4Line K m := by
          rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmi]
        have hjm : d4EmbPt (d4Line K j) (d4LinePoint j ts) ∈ d4Line K m := by
          rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmj]
        have hkm : d4EmbPt (d4Line K k) (d4LinePoint k t₂) ∈ d4Line K m := by
          rw [d4EmbPt_d4LinePoint, d4_incidence_iff, hmk]
        rw [lineProjHom_of_collinear_line h₁₂ h₂₃ him hjm hkm, d4EmbPt_d4LinePoint, d4PointSet_def]
        exact ⟨_, rfl⟩

/-- Every morphism in `lineConfigSubgroupoid (d4LineSet K)` maps the $3$ quadruple points of its
source line bijectively onto the $3$ quadruple points of its target line. -/
theorem d4_groupoid_preserves_points {K : Type*} [Field K] {L₁ L₃ : ProjLine K} {γ : L₁ ⟶ L₃}
    (hγ : γ ∈ (lineConfigSubgroupoid (d4LineSet K)).arrows L₁ L₃)
    (P : ℙ K L₁.coe.submodule) :
    d4EmbPt L₁ P ∈ d4PointSet K ↔ d4EmbPt L₃ (γ.toEquiv P) ∈ d4PointSet K := by
  let S : Subgroupoid (ProjLine K) :=
    { arrows L₁ L₃ := { f | ∀ Q, d4EmbPt L₁ Q ∈ d4PointSet K ↔
        d4EmbPt L₃ (f.toEquiv Q) ∈ d4PointSet K }
      inv := fun {_ _ f} hf Q ↦ by
        simpa [ProjLineHom.inv_toEquiv] using (hf (f.toEquiv.symm Q)).symm
      mul := fun {_ _ _ f} hf _ hg Q ↦ (hf Q).trans (hg (f.toEquiv Q)) }
  have hle : lineConfigSubgroupoid (d4LineSet K) ≤ S := by
    refine lineConfigSubgroupoid_le ?_ ?_
    · intro L _ Q
      simp
    · rintro L₁ L₂ L₃ hL₁ hL₂ hL₃ h₁₂ h₂₃ Q
      rw [d4LineSet_def] at hL₁ hL₂ hL₃
      obtain ⟨i, rfl⟩ := hL₁
      obtain ⟨j, rfl⟩ := hL₂
      obtain ⟨k, rfl⟩ := hL₃
      have hmap : ∀ R : ℙ K (d4Line K i).coe.submodule,
          d4EmbPt (d4Line K i) R ∈ d4PointSet K →
          d4EmbPt (d4Line K k) ((lineProjHom h₁₂ h₂₃).toEquiv R) ∈ d4PointSet K :=
        fun R hR ↦ d4_lineProjHom_maps_points h₁₂ h₂₃ R hR
      let f : Fin 3 → Fin 3 := fun t ↦
        Classical.choose ((mem_d4PointSet_iff_exists_d4LinePoint k _).mp
          (hmap (d4LinePoint i t) (by rw [d4EmbPt_d4LinePoint, d4PointSet_def]; exact ⟨_, rfl⟩)))
      have hf_spec : ∀ t : Fin 3,
          (lineProjHom h₁₂ h₂₃).toEquiv (d4LinePoint i t) = d4LinePoint k (f t) := fun t ↦
        Classical.choose_spec ((mem_d4PointSet_iff_exists_d4LinePoint k _).mp
          (hmap (d4LinePoint i t) (by rw [d4EmbPt_d4LinePoint, d4PointSet_def]; exact ⟨_, rfl⟩)))
      have hfinj : Function.Injective f := by
        intro t₁ t₂ ht
        have hpt : d4LinePoint i t₁ = d4LinePoint i t₂ :=
          (lineProjHom h₁₂ h₂₃).toEquiv.injective (by rw [hf_spec, hf_spec, ht])
        have heq := congrArg (d4EmbPt (d4Line K i)) hpt
        rw [d4EmbPt_d4LinePoint, d4EmbPt_d4LinePoint] at heq
        exact (congrArg Prod.fst (d4Points_injective K heq))
      have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
      constructor
      · exact hmap Q
      · intro hPk
        obtain ⟨tk, htk⟩ := (mem_d4PointSet_iff_exists_d4LinePoint k _).mp hPk
        obtain ⟨ti, rfl⟩ := hfsurj tk
        have hpi : Q = d4LinePoint i ti := (lineProjHom h₁₂ h₂₃).toEquiv.injective
          (by rw [htk, hf_spec])
        rw [hpi, d4EmbPt_d4LinePoint, d4PointSet_def]
        exact ⟨_, rfl⟩
  exact (Subgroupoid.le_iff _ _).mp hle hγ P

/-- The canonical $3$-point parameter subset `{0, 1, ∞}` in $\mathbb{P}^1_K$. -/
def d4StdThreePts (K : Type*) [Field K] : Set (OnePoint K) :=
  {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

/-- Definitional unfolding of `d4StdThreePts`. -/
theorem d4StdThreePts_def (K : Type*) [Field K] :
    d4StdThreePts K = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞} := by rfl

/-- Membership in `d4StdThreePts K`. -/
@[simp]
theorem mem_d4StdThreePts_iff (K : Type*) [Field K] (z : OnePoint K) :
    z ∈ d4StdThreePts K ↔ z = ((0 : K) : OnePoint K) ∨ z = ((1 : K) : OnePoint K) ∨ z = ∞ :=
  Iff.rfl

/-- On `d4Line K 0` and `d4Line K 1`, `(d4ParamLine K i).paramEquiv z` lies in `d4PointSet K` iff
`z ∈ d4StdThreePts K`. -/
theorem d4_paramEquiv_stdPts_iff {K : Type*} [Field K] [DecidableEq K] {i : Fin 16}
    (hi : i = 0 ∨ i = 1) (z : OnePoint K) :
    d4EmbPt (d4Line K i) ((d4ParamLine K i).paramEquiv z) ∈ d4PointSet K ↔
      z ∈ d4StdThreePts K := by
  have hinfty : d4EmbPt (d4Line K i) ((d4ParamLine K i).paramEquiv ∞) ∈ d4PointSet K := by
    rw [ParamLine.paramEquiv_infty, d4EmbPt, lineEmbed_mk, d4PointSet_def]
    rcases hi with rfl | rfl
    · refine ⟨(0, (0, 0)), ?_⟩
      rw [d4Point_def, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      ext j
      change (d4ParamLine K 0).p₀ j = (d4PointVec (0, (0, 0)) j : K)
      rw [d4ParamLine_p₀, d4RowVec_zero_zero]
    · refine ⟨(0, (0, 0)), ?_⟩
      rw [d4Point_def, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      ext j
      change (d4ParamLine K 1).p₀ j = (d4PointVec (0, (0, 0)) j : K)
      rw [d4ParamLine_p₀, d4RowVec_one_zero]
  have hzero : d4EmbPt (d4Line K i) ((d4ParamLine K i).paramEquiv ((0 : K) : OnePoint K)) ∈
      d4PointSet K := by
    rw [ParamLine.paramEquiv_coe, d4EmbPt, lineEmbed_mk, d4PointSet_def]
    rcases hi with rfl | rfl
    · refine ⟨(1, (0, 0)), ?_⟩
      rw [d4Point_def, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      ext j
      change (0 : K) * (d4ParamLine K 0).p₀ j + (d4ParamLine K 0).p₁ j =
        (d4PointVec (1, (0, 0)) j : K)
      rw [zero_mul, zero_add, d4ParamLine_p₁, d4RowVec_zero_one]
    · refine ⟨(1, (1, 0)), ?_⟩
      rw [d4Point_def, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      ext j
      change (0 : K) * (d4ParamLine K 1).p₀ j + (d4ParamLine K 1).p₁ j =
        (d4PointVec (1, (1, 0)) j : K)
      rw [zero_mul, zero_add, d4ParamLine_p₁, d4RowVec_one_one]
  have hone : d4EmbPt (d4Line K i) ((d4ParamLine K i).paramEquiv ((1 : K) : OnePoint K)) ∈
      d4PointSet K := by
    rw [ParamLine.paramEquiv_coe, d4EmbPt, lineEmbed_mk, d4PointSet_def]
    rcases hi with rfl | rfl
    · refine ⟨(2, (0, 0)), ?_⟩
      rw [d4Point_def, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      ext j
      change (1 : K) * (d4ParamLine K 0).p₀ j + (d4ParamLine K 0).p₁ j =
        (d4PointVec (2, (0, 0)) j : K)
      rw [one_mul, d4ParamLine_p₀, d4ParamLine_p₁, ← Int.cast_add, ← Pi.add_apply,
        d4RowVec_zero_add]
    · refine ⟨(2, (1, 0)), ?_⟩
      rw [d4Point_def, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      ext j
      change (1 : K) * (d4ParamLine K 1).p₀ j + (d4ParamLine K 1).p₁ j =
        (d4PointVec (2, (1, 0)) j : K)
      rw [one_mul, d4ParamLine_p₀, d4ParamLine_p₁, ← Int.cast_add, ← Pi.add_apply,
        d4RowVec_one_add]
  constructor
  · intro hz
    obtain ⟨tk, htk⟩ := (mem_d4PointSet_iff_exists_d4LinePoint i _).mp hz
    let map3 : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞]
    have hinj3 : Function.Injective map3 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [map3] at hab ⊢
    have h3 : ∀ a : Fin 3, ∃ t : Fin 3,
        (d4ParamLine K i).paramEquiv (map3 a) = d4LinePoint i t := by
      intro a
      rw [← mem_d4PointSet_iff_exists_d4LinePoint i]
      fin_cases a
      · exact hzero
      · exact hone
      · exact hinfty
    let lift3 : Fin 3 → Fin 3 := fun a ↦ Classical.choose (h3 a)
    have hlift_spec : ∀ a : Fin 3,
        (d4ParamLine K i).paramEquiv (map3 a) = d4LinePoint i (lift3 a) := fun a ↦
      Classical.choose_spec (h3 a)
    have hinj_lift : Function.Injective lift3 := by
      intro a b hab
      apply hinj3
      apply (d4ParamLine K i).paramEquiv.injective
      rw [hlift_spec, hlift_spec, hab]
    have hsurj_lift : Function.Surjective lift3 := Finite.injective_iff_surjective.mp hinj_lift
    obtain ⟨a, ha⟩ := hsurj_lift tk
    have hza : z = map3 a := (d4ParamLine K i).paramEquiv.injective (by rw [htk, ← ha, hlift_spec])
    rw [hza]
    fin_cases a <;> simp [map3]
  · rintro (rfl | rfl | rfl)
    · exact hzero
    · exact hone
    · exact hinfty

end KettingerProof

end Papers.arxiv_2511_05454
