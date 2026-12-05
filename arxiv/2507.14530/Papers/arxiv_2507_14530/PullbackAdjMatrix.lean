module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14530.PullbackBundles
public import Papers.arxiv_2507_14530.VoltageBundles

/-!
# Pullback Voltage Functions and Adjacency Matrices of Pullback Bundles

Formalization of Remark 3.4 (lines 628–642), Example 3.7 (lines 667–677), and Section 3.1
(*Adjacency matrix of the pullback of graph bundles*, lines 749–883, including Theorem 3.12) of
Yanga Bavuma, Francesco G. Russo, and Stefano Spessato, *On the subdirect product of graph
bundles* (`arXiv:2507.14530`), inside `namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Pullback voltage functions**: `VoltageFn.pullback`, `VoltageFn.pullback_def`,
  `VoltageFn.pullback_apply_of_eq`, `VoltageFn.pullback_apply_of_adj`, `VoltageFn.pullback_comp`,
  `VoltageFn.pullback_id`, `VoltageFn.pullback_triv`, `pullbackVoltageBundleIso`,
  `pullbackVoltageBundleIso_apply`, `pullbackVoltageBundleIso_symm_apply`,
  `bundleEquiv_pullback_voltageProd`.
- **Concrete pullback voltage example**: `pullback_cycleCover6To3_moebiusLadder3Voltage_toFun`,
  `pullback_cycleCover6To3_moebiusLadder3Voltage_eq_fin2SwapIso_iff`,
  `pullback_cycleCover6To3_moebiusLadder3Voltage_eq_one_iff`,
  `bundleEquiv_pullback_cycleCover6To3_voltage`,
  `isTrivialBundle_pullback_cycleCover6To3_voltage`.
- **Incidence and Hadamard pullback matrix formula**: `WeakHom.fiberIncMatrix`,
  `WeakHom.fiberIncMatrix_def`, `WeakHom.fiberIncMatrix_apply`,
  `WeakHom.transpose_mul_mul_fiberIncMatrix_apply`,
  `WeakHom.transpose_mul_fiberIncMatrix_apply`, `WeakHom.fiberIncMatrix_id`,
  `pullbackMaskMatrix`, `pullbackMaskMatrix_def`, `pullbackMaskMatrix_one`,
  `pullbackMaskMatrix_of_ne_one`, `pullbackMaskMatrix_apply_one`,
  `pullbackMaskMatrix_apply_of_ne_one`, `adjMatrix_hadamard_pullbackMaskMatrix`,
  `adjMatrix_voltageProd_pullback`, `adjMatrix_voltageProd_pullback_id`.
- **Concrete matrix witnesses**: `fiberIncMatrix_cycleCover6To3_eq`,
  `transpose_mul_fiberIncMatrix_cycleCover6To3_eq`,
  `pullbackMaskMatrix_cycleCover6To3_one_eq`, `pullbackMaskMatrix_cycleCover6To3_swap_eq`,
  `adjMatrix_hadamard_pullbackMaskMatrix_cycleCover6To3_one`,
  `adjMatrix_hadamard_pullbackMaskMatrix_cycleCover6To3_swap`,
  `adjMatrix_voltageProd_pullback_cycleCover6To3_eq`, `card_fin_six_ne_card_fin_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`):
- Remark 3.4 and Equations (3.1)–(3.2) (lines 628–642;
  line 637 prints `\psi` for `\phi`): `VoltageFn.pullback`, `pullbackVoltageBundleIso`,
  `bundleEquiv_pullback_voltageProd`.
- Example 3.7 (, lines 667–677):
  `pullback_cycleCover6To3_moebiusLadder3Voltage_toFun`,
  `bundleEquiv_pullback_cycleCover6To3_voltage`,
  `isTrivialBundle_pullback_cycleCover6To3_voltage` (using the `0`-based remainder convention
  `(cycleCover6To3 x).val = x.val % 3` matching `cycleCover6To3` and `moebiusLadder3Voltage`, so
  the twisted edges lie on `{2, 3}` and `{5, 0}`).
- Section 3.1 (lines 749–883; line 766 prints `V_{C_2}` for `V_{C_3}` and line 804 prints
  `\mathrm{Aut}(\Gamma)` for `\mathrm{Aut}(F)` and "Remark 3.14" for Equation (3.14)), Equations
  (3.12), (3.14), (3.15), (3.17), and Theorem 3.12:
  `WeakHom.fiberIncMatrix`, `WeakHom.transpose_mul_fiberIncMatrix_apply`, `pullbackMaskMatrix`,
  `adjMatrix_hadamard_pullbackMaskMatrix`, `adjMatrix_voltageProd_pullback` (with explicit
  `[Fintype (F ≃g F)]`), and the concrete `ℤ`-matrix witnesses on `cycleCover6To3 : C₆ → C₃`.

## Formalization notes

In `main.tex` (`arXiv:2507.14530`):
- In Theorem 3.12 (lines 784–797):
  - Equation (3.15) (line 787) writes `+ I_{|V_\Gamma|} \otimes F` in place
    of `+ I_{|V_\Gamma|} \otimes A_F` (the adjacency matrix of `F`).
  - Equation (3.16) (line 792) writes `I_{|V_\Gamma|}` inside
    `M_f^T(I_{|V_\Gamma|} + A_{\Gamma'}(\psi))M_f` in place of `I_{|V_{\Gamma'}|}`; since `M_f` has
    size `|V_{\Gamma'}| \times |V_\Gamma|` and `A_{\Gamma'}(\psi)` has size
    `|V_{\Gamma'}| \times |V_{\Gamma'}|`, the inner identity matrix has size `|V_{\Gamma'}|`
    (witnessed on `cycleCover6To3 : C_6 → C_3` by `card_fin_six_ne_card_fin_three`, since
    `Fintype.card (Fin 6) ≠ Fintype.card (Fin 3)`).
- Example 3.14, Equation (3.20) (line 880) writes `B_{p,A}` for `B_{p,\alpha}` and
  `I_6 \otimes I_2 \otimes \overline{I}_2` for `I_6 \otimes \overline{I}_2`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_14530

open SimpleGraph
open scoped Papers.arxiv_2507_14530

/-! ### 1. Pullback of Voltage Functions and Voltage Bundle Equivalence -/

section PullbackVoltage

variable {V_Γ V_Γ' V_Γ₁ V_Γ₂ V_Γ₃ V_F : Type*}
  {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
  {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂} {Γ₃ : SimpleGraph V_Γ₃}
  {F : SimpleGraph V_F}

namespace VoltageFn

/-- The **pullback voltage function** `φ.pullback f` along a weak morphism `f : WeakHom Γ Γ'`
assigns `1` to edges collapsed by `f` and `φ.toFun` on the image edge otherwise. -/
noncomputable def pullback (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F) : VoltageFn Γ F where
  toFun {v w} hvw := by
    classical
    exact if hf : f v = f w then 1 else φ.toFun ((f.map_adj_or_eq hvw).resolve_left hf)
  symm' {v w} hvw := by
    classical
    by_cases hf : f v = f w
    · have hfs : f w = f v := hf.symm
      rw [dite_eq_left_of_eq_true (eq_true hfs), dite_eq_left_of_eq_true (eq_true hf), inv_one]
    · have hfs : f w ≠ f v := fun h ↦ hf h.symm
      rw [dite_eq_right_of_eq_false (eq_false hfs), dite_eq_right_of_eq_false (eq_false hf)]
      exact φ.symm ((f.map_adj_or_eq hvw).resolve_left hf)

/-- Definitional expansion of `VoltageFn.pullback`. -/
theorem pullback_def (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F) {v w : V_Γ} (hvw : Γ.Adj v w) :
    (φ.pullback f).toFun hvw = by
      classical
      exact if hf : f v = f w then 1
        else φ.toFun ((f.map_adj_or_eq hvw).resolve_left hf) :=
  rfl

/-- When `f` collapses an edge `hvw : Γ.Adj v w` (`f v = f w`), `(φ.pullback f).toFun hvw` is `1`.
-/
@[simp, grind =]
theorem pullback_apply_of_eq (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    {v w : V_Γ} (hvw : Γ.Adj v w) (hf : f v = f w) :
    (φ.pullback f).toFun hvw = 1 := by
  classical
  rw [pullback_def]
  simp only [hf, ↓reduceDIte]

/-- When `f` maps `hvw : Γ.Adj v w` to an edge `hf : Γ'.Adj (f v) (f w)`,
`(φ.pullback f).toFun hvw` equals `φ.toFun hf`. -/
@[simp, grind =]
theorem pullback_apply_of_adj (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    {v w : V_Γ} (hvw : Γ.Adj v w) (hf : Γ'.Adj (f v) (f w)) :
    (φ.pullback f).toFun hvw = φ.toFun hf := by
  classical
  have hne : f v ≠ f w := Γ'.ne_of_adj hf
  rw [pullback_def]
  simp only [hne, ↓reduceDIte]

/-- Functoriality of voltage pullback under composition of weak morphisms:
`f^*(g^*φ) = (g ∘ f)^*φ`. -/
@[simp]
theorem pullback_comp (f : WeakHom Γ₁ Γ₂) (g : WeakHom Γ₂ Γ₃) (φ : VoltageFn Γ₃ F) :
    (φ.pullback g).pullback f = φ.pullback (g.comp f) := by
  apply VoltageFn.ext
  funext v w hvw
  by_cases hf : f v = f w
  · have hgf : (g.comp f) v = (g.comp f) w := congrArg g hf
    rw [pullback_apply_of_eq f (φ.pullback g) hvw hf,
      pullback_apply_of_eq (g.comp f) φ hvw hgf]
  · have hfadj : Γ₂.Adj (f v) (f w) := (f.map_adj_or_eq hvw).resolve_left hf
    rw [pullback_apply_of_adj f (φ.pullback g) hvw hfadj]
    by_cases hg : g (f v) = g (f w)
    · have hgf : (g.comp f) v = (g.comp f) w := hg
      rw [pullback_apply_of_eq g φ hfadj hg,
        pullback_apply_of_eq (g.comp f) φ hvw hgf]
    · have hgadj : Γ₃.Adj (g (f v)) (g (f w)) := (g.map_adj_or_eq hfadj).resolve_left hg
      rw [pullback_apply_of_adj g φ hfadj hgadj,
        pullback_apply_of_adj (g.comp f) φ hvw hgadj]
      rfl

/-- Pulling back a voltage function along the identity weak morphism leaves it unchanged. -/
@[simp]
theorem pullback_id (φ : VoltageFn Γ F) : φ.pullback (WeakHom.id Γ) = φ := by
  apply VoltageFn.ext
  funext v w hvw
  rw [pullback_apply_of_adj (WeakHom.id Γ) φ hvw hvw]
  rfl

/-- Pulling back the trivial voltage function yields the trivial voltage function. -/
@[simp]
theorem pullback_triv (f : WeakHom Γ Γ') (F : SimpleGraph V_F) :
    (VoltageFn.triv Γ' F).pullback f = VoltageFn.triv Γ F := by
  apply VoltageFn.ext
  funext v w hvw
  by_cases hf : f v = f w
  · rw [pullback_apply_of_eq f _ hvw hf, triv_toFun]
  · have hfadj : Γ'.Adj (f v) (f w) := (f.map_adj_or_eq hvw).resolve_left hf
    rw [pullback_apply_of_adj f _ hvw hfadj, triv_toFun, triv_toFun]

end VoltageFn

/-- Explicit bundle isomorphism identifying the pullback of
`(voltageProd Γ' F φ, voltageProj Γ' F φ)` along `f : WeakHom Γ Γ'` with
`(voltageProd Γ F (φ.pullback f), voltageProj Γ F (φ.pullback f))`. -/
def pullbackVoltageBundleIso (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F) :
    BundleIso (pullbackGraph f (voltageProd Γ' F φ) (voltageProj Γ' F φ))
      (pullbackProj f (voltageProd Γ' F φ) (voltageProj Γ' F φ))
      (voltageProd Γ F (φ.pullback f)) (voltageProj Γ F (φ.pullback f)) where
  toIso :=
    { toFun := fun u ↦ (u.1.1, u.1.2.2)
      invFun := fun x ↦ ⟨(x.1, (f x.1, x.2)), rfl⟩
      left_inv := fun u ↦ by
        dsimp only
        exact Subtype.ext (Prod.ext rfl (Prod.ext (by simpa [voltageProj_apply] using u.2) rfl))
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : f a.1.1 = a.1.2.1 := a.2
        have hb : f b.1.1 = b.1.2.1 := b.2
        have hcongr_adj : ∀ {x₁ x₂ y₁ y₂ : V_Γ'}, x₁ = x₂ → y₁ = y₂ →
            ∀ (h₁ : Γ'.Adj x₁ y₁) (h₂ : Γ'.Adj x₂ y₂), φ.toFun h₁ = φ.toFun h₂ :=
          fun hx hy _ _ ↦ by subst hx hy; rfl
        dsimp only [Equiv.coe_fn_mk]
        rw [voltageProd_adj, pullbackGraph_adj]
        constructor
        · rintro (⟨hΓ, hf⟩ | ⟨hvw, hF⟩)
          · by_cases hfeq : f a.1.1 = f b.1.1
            · rw [VoltageFn.pullback_apply_of_eq f φ hΓ hfeq, RelIso.coe_one, id_eq] at hf
              exact Or.inr (Or.inl ⟨hΓ, hfeq, Prod.ext (ha.symm.trans (hfeq.trans hb)) hf.symm⟩)
            · have hfadj : Γ'.Adj (f a.1.1) (f b.1.1) := (f.map_adj_or_eq hΓ).resolve_left hfeq
              have hfadj' : Γ'.Adj a.1.2.1 b.1.2.1 := ha ▸ hb ▸ hfadj
              rw [VoltageFn.pullback_apply_of_adj f φ hΓ hfadj,
                hcongr_adj ha hb hfadj hfadj'] at hf
              refine Or.inr (Or.inr ⟨hΓ, hfadj, ?_⟩)
              exact (voltageProd_adj_of_fst_ne (by rw [← ha, ← hb]; exact hfeq)).mpr
                ⟨hfadj', hf⟩
          · refine Or.inl ⟨hvw, ?_⟩
            exact (voltageProd_adj_of_fst_eq (by rw [← ha, ← hb, hvw])).mpr hF
        · rintro (⟨hvw, hvp⟩ | ⟨hΓ, _, heq⟩ | ⟨hΓ, hfadj, hvp⟩)
          · have hfst : a.1.2.1 = b.1.2.1 := ha.symm.trans ((congrArg f hvw).trans hb)
            exact Or.inr ⟨hvw, (voltageProd_adj_of_fst_eq hfst).mp hvp⟩
          · refine Or.inl ⟨hΓ, ?_⟩
            have hsnd : a.1.2.2 = b.1.2.2 := congrArg Prod.snd heq
            have hfeq : f a.1.1 = f b.1.1 := ha.trans ((congrArg Prod.fst heq).trans hb.symm)
            rw [VoltageFn.pullback_apply_of_eq f φ hΓ hfeq, RelIso.coe_one, id_eq, hsnd]
          · have hne : a.1.2.1 ≠ b.1.2.1 := by
              rw [← ha, ← hb]; exact Γ'.ne_of_adj hfadj
            obtain ⟨h', hf'⟩ := (voltageProd_adj_of_fst_ne hne).mp hvp
            refine Or.inl ⟨hΓ, ?_⟩
            rw [VoltageFn.pullback_apply_of_adj f φ hΓ hfadj, ← hcongr_adj ha.symm hb.symm h' hfadj]
            exact hf' }
  proj_comp := fun _ ↦ rfl

/-- Forward map evaluation of `pullbackVoltageBundleIso`. -/
theorem pullbackVoltageBundleIso_apply (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    (u : {vx : V_Γ × (V_Γ' × V_F) // f vx.1 = voltageProj Γ' F φ vx.2}) :
    pullbackVoltageBundleIso f φ u = (u.1.1, u.1.2.2) :=
  rfl

/-- Inverse map evaluation of `pullbackVoltageBundleIso`. -/
theorem pullbackVoltageBundleIso_symm_apply (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    (x : V_Γ × V_F) :
    ((pullbackVoltageBundleIso f φ).symm x).1 = (x.1, (f x.1, x.2)) :=
  rfl

/-- Bundle equivalence identifying the pullback of `(voltageProd Γ' F φ, voltageProj Γ' F φ)`
along `f : WeakHom Γ Γ'` with `(voltageProd Γ F (φ.pullback f), voltageProj Γ F (φ.pullback f))`. -/
theorem bundleEquiv_pullback_voltageProd (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F) :
    BundleEquiv (pullbackGraph f (voltageProd Γ' F φ) (voltageProj Γ' F φ))
      (pullbackProj f (voltageProd Γ' F φ) (voltageProj Γ' F φ))
      (voltageProd Γ F (φ.pullback f)) (voltageProj Γ F (φ.pullback f)) :=
  (pullbackVoltageBundleIso f φ).toBundleEquiv

end PullbackVoltage

/-! ### 2. Concrete Pullback Voltage Example (`C₆ → C₃`) -/

section ConcretePullbackVoltage

private theorem preservesEdges_cycleCover6To3 : cycleCover6To3.PreservesEdges :=
  preservesEdges_cycleCover (n := 3) (k := 2) (by decide) (by decide)

/-- Explicit evaluation of `moebiusLadder3Voltage.pullback cycleCover6To3`: it assigns
`fin2SwapIso` on the edges `{2, 3}` and `{5, 0}` of `C₆` and `1` on all other edges. -/
theorem pullback_cycleCover6To3_moebiusLadder3Voltage_toFun {v w : Fin 6}
    (hvw : (cycleGraph 6).Adj v w) :
    (moebiusLadder3Voltage.pullback cycleCover6To3).toFun hvw =
      if (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨ (v = 5 ∧ w = 0) ∨ (v = 0 ∧ w = 5)
      then fin2SwapIso else 1 := by
  have hcase : ∀ (a b : Fin 6) (hab : (cycleGraph 6).Adj a b),
      moebiusLadder3Voltage.toFun (preservesEdges_cycleCover6To3 hab) =
        if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 5 ∧ b = 0) ∨ (a = 0 ∧ b = 5)
        then fin2SwapIso else 1 := by
    decide
  rw [VoltageFn.pullback_apply_of_adj cycleCover6To3 moebiusLadder3Voltage hvw
    (preservesEdges_cycleCover6To3 hvw)]
  exact hcase v w hvw

/-- `moebiusLadder3Voltage.pullback cycleCover6To3` takes value `fin2SwapIso` on `hvw` if and only
if `{v, w} = {2, 3}` or `{v, w} = {5, 0}`. -/
theorem pullback_cycleCover6To3_moebiusLadder3Voltage_eq_fin2SwapIso_iff {v w : Fin 6}
    (hvw : (cycleGraph 6).Adj v w) :
    (moebiusLadder3Voltage.pullback cycleCover6To3).toFun hvw = fin2SwapIso ↔
      (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨ (v = 5 ∧ w = 0) ∨ (v = 0 ∧ w = 5) := by
  rw [pullback_cycleCover6To3_moebiusLadder3Voltage_toFun hvw]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · refine ⟨fun heq ↦ False.elim ?_, fun h' ↦ absurd h' h⟩
    exact (by decide : (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) ≠ fin2SwapIso) heq

/-- `moebiusLadder3Voltage.pullback cycleCover6To3` takes value `1` on `hvw` if and only if
`{v, w}` is neither `{2, 3}` nor `{5, 0}`. -/
theorem pullback_cycleCover6To3_moebiusLadder3Voltage_eq_one_iff {v w : Fin 6}
    (hvw : (cycleGraph 6).Adj v w) :
    (moebiusLadder3Voltage.pullback cycleCover6To3).toFun hvw = 1 ↔
      ¬ ((v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨ (v = 5 ∧ w = 0) ∨ (v = 0 ∧ w = 5)) := by
  rw [pullback_cycleCover6To3_moebiusLadder3Voltage_toFun hvw]
  split_ifs with h
  · refine ⟨fun heq ↦ False.elim ?_, fun hn ↦ absurd h hn⟩
    exact (by decide : fin2SwapIso ≠ 1) heq
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- The voltage product bundle of `moebiusLadder3Voltage.pullback cycleCover6To3` over `C₆` is
bundle equivalent to `(moebiusLadder62, moebiusLadder62Proj)` (and hence trivial). -/
theorem bundleEquiv_pullback_cycleCover6To3_voltage :
    BundleEquiv
      (voltageProd (cycleGraph 6) (completeGraph (Fin 2))
        (moebiusLadder3Voltage.pullback cycleCover6To3))
      (voltageProj (cycleGraph 6) (completeGraph (Fin 2))
        (moebiusLadder3Voltage.pullback cycleCover6To3))
      moebiusLadder62 moebiusLadder62Proj := by
  have h1 := (bundleEquiv_pullback_voltageProd cycleCover6To3 moebiusLadder3Voltage).symm
  have h2 := bundleEquiv_moebiusLadder3_voltageProd.symm.pullback cycleCover6To3
  exact (h1.trans h2).trans bundleEquiv_pullback_cycleCover6To3_moebiusLadder3

/-- The voltage product bundle of `moebiusLadder3Voltage.pullback cycleCover6To3` over `C₆` is a
trivial `K₂`-graph bundle over `C₆`. -/
theorem isTrivialBundle_pullback_cycleCover6To3_voltage :
    IsTrivialBundle (completeGraph (Fin 2))
      (voltageProd (cycleGraph 6) (completeGraph (Fin 2))
        (moebiusLadder3Voltage.pullback cycleCover6To3))
      (cycleGraph 6)
      (voltageProj (cycleGraph 6) (completeGraph (Fin 2))
        (moebiusLadder3Voltage.pullback cycleCover6To3)) :=
  isTrivialBundle_moebiusLadder62.of_bundleEquiv bundleEquiv_pullback_cycleCover6To3_voltage

end ConcretePullbackVoltage

/-! ### 3. Fiber Incidence Matrix and Hadamard Pullback Matrix Formula -/

section FiberIncidenceAndMask

variable {V_Γ V_Γ' V_F : Type*} {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
  {F : SimpleGraph V_F}

/-- The **fiber incidence matrix** `f.fiberIncMatrix R : Matrix V_Γ' V_Γ R` of a weak morphism
`f : WeakHom Γ Γ'` has `(w, v)`-entry `1` if `f v = w` and `0` otherwise. -/
def WeakHom.fiberIncMatrix (f : WeakHom Γ Γ') (R : Type*) [Zero R] [One R] [DecidableEq V_Γ'] :
    Matrix V_Γ' V_Γ R :=
  Matrix.of fun w v ↦ if f v = w then 1 else 0

/-- Definitional expansion of `WeakHom.fiberIncMatrix`. -/
theorem WeakHom.fiberIncMatrix_def (f : WeakHom Γ Γ') (R : Type*) [Zero R] [One R]
    [DecidableEq V_Γ'] :
    f.fiberIncMatrix R = Matrix.of fun w v ↦ if f v = w then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `WeakHom.fiberIncMatrix`. -/
@[simp, grind =]
theorem WeakHom.fiberIncMatrix_apply (f : WeakHom Γ Γ') (R : Type*) [Zero R] [One R]
    [DecidableEq V_Γ'] (w : V_Γ') (v : V_Γ) :
    f.fiberIncMatrix R w v = if f v = w then 1 else 0 :=
  rfl

/-- Conjugating any `V_Γ' × V_Γ'` matrix `X` by `f.fiberIncMatrix R` evaluates entry `(v, w)` at
`(f v, f w)`. -/
@[simp]
theorem WeakHom.transpose_mul_mul_fiberIncMatrix_apply (f : WeakHom Γ Γ') {R : Type*} [Semiring R]
    [DecidableEq V_Γ'] [Fintype V_Γ'] (X : Matrix V_Γ' V_Γ' R) (v w : V_Γ) :
    ((f.fiberIncMatrix R)ᵀ * X * f.fiberIncMatrix R) v w = X (f v) (f w) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fiberIncMatrix_apply]
  rw [Finset.sum_eq_single (f w)]
  · rw [Finset.sum_eq_single (f v)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hmem
      exact absurd (Finset.mem_univ (f v)) hmem
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hmem
    exact absurd (Finset.mem_univ (f w)) hmem

/-- The `(v, w)`-entry of `(f.fiberIncMatrix R)ᵀ * f.fiberIncMatrix R` is `1` if `f v = f w` and
`0` otherwise. -/
@[simp, grind =]
theorem WeakHom.transpose_mul_fiberIncMatrix_apply (f : WeakHom Γ Γ') (R : Type*) [Semiring R]
    [DecidableEq V_Γ'] [Fintype V_Γ'] (v w : V_Γ) :
    ((f.fiberIncMatrix R)ᵀ * f.fiberIncMatrix R) v w = if f v = f w then 1 else 0 := by
  have hmul : (f.fiberIncMatrix R)ᵀ * f.fiberIncMatrix R =
      (f.fiberIncMatrix R)ᵀ * (1 : Matrix V_Γ' V_Γ' R) * f.fiberIncMatrix R := by
    rw [Matrix.mul_one]
  rw [hmul, f.transpose_mul_mul_fiberIncMatrix_apply, Matrix.one_apply]

/-- The fiber incidence matrix of the identity weak morphism is the identity matrix. -/
@[simp]
theorem WeakHom.fiberIncMatrix_id (Γ : SimpleGraph V_Γ) (R : Type*) [Zero R] [One R]
    [DecidableEq V_Γ] :
    (WeakHom.id Γ).fiberIncMatrix R = (1 : Matrix V_Γ V_Γ R) := by
  ext w v
  rw [WeakHom.fiberIncMatrix_apply, Matrix.one_apply]
  by_cases h : v = w
  · simp [h]
  · simp [h, Ne.symm h]

/-- The **pullback mask matrix** `pullbackMaskMatrix f φ ψ R : Matrix V_Γ V_Γ R` appearing in
the pullback voltage-bundle adjacency decomposition:
- `M_fᵀ * (1 + A_{Γ'}(1)) * M_f` when `ψ = 1`,
- `M_fᵀ * A_{Γ'}(ψ) * M_f` when `ψ ≠ 1`. -/
noncomputable def pullbackMaskMatrix (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F) (ψ : F ≃g F)
    (R : Type*) [Semiring R] [DecidableEq V_Γ'] [Fintype V_Γ'] : Matrix V_Γ V_Γ R := by
  classical
  exact if ψ = 1 then
    (f.fiberIncMatrix R)ᵀ * ((1 : Matrix V_Γ' V_Γ' R) + voltageBundleAdjMatrix Γ' φ 1 R) *
      f.fiberIncMatrix R
  else
    (f.fiberIncMatrix R)ᵀ * voltageBundleAdjMatrix Γ' φ ψ R * f.fiberIncMatrix R

/-- Definitional expansion of `pullbackMaskMatrix`. -/
theorem pullbackMaskMatrix_def (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F) (ψ : F ≃g F)
    (R : Type*) [Semiring R] [DecidableEq V_Γ'] [Fintype V_Γ'] :
    pullbackMaskMatrix f φ ψ R = by
      classical
      exact if ψ = 1 then
        (f.fiberIncMatrix R)ᵀ * ((1 : Matrix V_Γ' V_Γ' R) + voltageBundleAdjMatrix Γ' φ 1 R) *
          f.fiberIncMatrix R
      else
        (f.fiberIncMatrix R)ᵀ * voltageBundleAdjMatrix Γ' φ ψ R * f.fiberIncMatrix R :=
  rfl

/-- Evaluation of `pullbackMaskMatrix` at `ψ = 1`. -/
theorem pullbackMaskMatrix_one (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    (R : Type*) [Semiring R] [DecidableEq V_Γ'] [Fintype V_Γ'] :
    pullbackMaskMatrix f φ 1 R =
      (f.fiberIncMatrix R)ᵀ * ((1 : Matrix V_Γ' V_Γ' R) + voltageBundleAdjMatrix Γ' φ 1 R) *
        f.fiberIncMatrix R := by
  classical
  rw [pullbackMaskMatrix_def]
  simp only [↓reduceIte]

/-- Evaluation of `pullbackMaskMatrix` at `ψ ≠ 1`. -/
theorem pullbackMaskMatrix_of_ne_one (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    {ψ : F ≃g F} (hψ : ψ ≠ 1) (R : Type*) [Semiring R] [DecidableEq V_Γ'] [Fintype V_Γ'] :
    pullbackMaskMatrix f φ ψ R =
      (f.fiberIncMatrix R)ᵀ * voltageBundleAdjMatrix Γ' φ ψ R * f.fiberIncMatrix R := by
  classical
  rw [pullbackMaskMatrix_def]
  simp only [hψ, ↓reduceIte]

/-- Entrywise evaluation of `pullbackMaskMatrix` at `ψ = 1`. -/
theorem pullbackMaskMatrix_apply_one (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    (R : Type*) [Semiring R] [DecidableEq V_Γ'] [Fintype V_Γ'] (v w : V_Γ) :
    pullbackMaskMatrix f φ 1 R v w =
      (if f v = f w then 1 else 0) + voltageBundleAdjMatrix Γ' φ 1 R (f v) (f w) := by
  rw [pullbackMaskMatrix_one, f.transpose_mul_mul_fiberIncMatrix_apply, Matrix.add_apply,
    Matrix.one_apply]

/-- Entrywise evaluation of `pullbackMaskMatrix` at `ψ ≠ 1`. -/
theorem pullbackMaskMatrix_apply_of_ne_one (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    {ψ : F ≃g F} (hψ : ψ ≠ 1) (R : Type*) [Semiring R] [DecidableEq V_Γ'] [Fintype V_Γ']
    (v w : V_Γ) :
    pullbackMaskMatrix f φ ψ R v w = voltageBundleAdjMatrix Γ' φ ψ R (f v) (f w) := by
  rw [pullbackMaskMatrix_of_ne_one f φ hψ R, f.transpose_mul_mul_fiberIncMatrix_apply]

/-- Key Hadamard identity: for every `ψ : F ≃g F`,
`Γ.adjMatrix R ⊙ pullbackMaskMatrix f φ ψ R = voltageBundleAdjMatrix Γ (φ.pullback f) ψ R`. -/
theorem adjMatrix_hadamard_pullbackMaskMatrix (f : WeakHom Γ Γ') (φ : VoltageFn Γ' F)
    (ψ : F ≃g F) (R : Type*) [Semiring R] [DecidableEq V_Γ'] [Fintype V_Γ']
    [DecidableRel Γ.Adj] :
    Γ.adjMatrix R ⊙ pullbackMaskMatrix f φ ψ R =
      voltageBundleAdjMatrix Γ (φ.pullback f) ψ R := by
  classical
  ext v w
  rw [Matrix.hadamard_apply, adjMatrix_apply]
  by_cases hvw : Γ.Adj v w
  · simp only [hvw, ↓reduceIte, one_mul]
    rw [voltageBundleAdjMatrix_apply_of_adj _ _ _ hvw]
    by_cases hψ : ψ = 1
    · subst hψ
      rw [pullbackMaskMatrix_apply_one]
      by_cases hf : f v = f w
      · have hnot : ¬ Γ'.Adj (f v) (f w) := fun hadj ↦ Γ'.loopless.irrefl (f v) (hf ▸ hadj)
        rw [voltageBundleAdjMatrix_apply_of_not_adj _ _ _ hnot, add_zero,
          VoltageFn.pullback_apply_of_eq f φ hvw hf]
        simp [hf]
      · have hfadj : Γ'.Adj (f v) (f w) := (f.map_adj_or_eq hvw).resolve_left hf
        rw [voltageBundleAdjMatrix_apply_of_adj _ _ _ hfadj,
          VoltageFn.pullback_apply_of_adj f φ hvw hfadj]
        simp [hf]
    · rw [pullbackMaskMatrix_apply_of_ne_one f φ hψ R]
      by_cases hf : f v = f w
      · have hnot : ¬ Γ'.Adj (f v) (f w) := fun hadj ↦ Γ'.loopless.irrefl (f v) (hf ▸ hadj)
        rw [voltageBundleAdjMatrix_apply_of_not_adj _ _ _ hnot,
          VoltageFn.pullback_apply_of_eq f φ hvw hf]
        simp [Ne.symm hψ]
      · have hfadj : Γ'.Adj (f v) (f w) := (f.map_adj_or_eq hvw).resolve_left hf
        rw [voltageBundleAdjMatrix_apply_of_adj _ _ _ hfadj,
          VoltageFn.pullback_apply_of_adj f φ hvw hfadj]
  · simp [hvw, voltageBundleAdjMatrix_apply_of_not_adj _ _ _ hvw]

/-- **Adjacency matrix of the pullback of a voltage graph bundle** over any semiring `R`:
`A_{Γ ×_{f^* φ} F} = ∑ ψ : F ≃g F, (A_Γ ⊙ B_{f, ψ}) ⊗ₖ perm(ψ) + I_{|V_Γ|} ⊗ₖ A_F`. -/
theorem adjMatrix_voltageProd_pullback [DecidableEq V_Γ] [DecidableEq V_Γ'] [DecidableEq V_F]
    [Fintype V_Γ'] (f : WeakHom Γ Γ') (F : SimpleGraph V_F) [Fintype (F ≃g F)]
    (φ : VoltageFn Γ' F) (R : Type*) [Semiring R] [DecidableRel Γ.Adj] [DecidableRel F.Adj] :
    (voltageProd Γ F (φ.pullback f)).adjMatrix R =
      (∑ ψ : F ≃g F, (Γ.adjMatrix R ⊙ pullbackMaskMatrix f φ ψ R) ⊗ₖ
        Equiv.Perm.permMatrix R ψ.toEquiv) +
        (1 : Matrix V_Γ V_Γ R) ⊗ₖ F.adjMatrix R := by
  rw [adjMatrix_voltageProd]
  congr 1
  exact Finset.sum_congr rfl fun ψ _ ↦ by rw [adjMatrix_hadamard_pullbackMaskMatrix]

/-- Coherence with `adjMatrix_voltageProd` when `f = WeakHom.id Γ`. -/
theorem adjMatrix_voltageProd_pullback_id [DecidableEq V_Γ] [DecidableEq V_F] [Fintype V_Γ]
    (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) [Fintype (F ≃g F)] (φ : VoltageFn Γ F)
    (R : Type*) [Semiring R] [DecidableRel Γ.Adj] [DecidableRel F.Adj] :
    (∑ ψ : F ≃g F, (Γ.adjMatrix R ⊙ pullbackMaskMatrix (WeakHom.id Γ) φ ψ R) ⊗ₖ
        Equiv.Perm.permMatrix R ψ.toEquiv) +
        (1 : Matrix V_Γ V_Γ R) ⊗ₖ F.adjMatrix R =
      (voltageProd Γ F φ).adjMatrix R := by
  rw [← adjMatrix_voltageProd_pullback (WeakHom.id Γ) F φ R, VoltageFn.pullback_id]

end FiberIncidenceAndMask

/-! ### 4. Concrete Matrix Verification on `C₆ → C₃` -/

section ConcreteMatrixExample

private lemma aut_fin_two_eq (ψ : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) :
    ψ = 1 ∨ ψ = fin2SwapIso := by
  have hne : ψ 0 ≠ ψ 1 := ψ.injective.ne (by decide)
  generalize h0 : ψ 0 = a
  generalize h1 : ψ 1 = b
  fin_cases a <;> fin_cases b
  · exact absurd (h0.trans h1.symm) hne
  · left; refine RelIso.ext fun x ↦ ?_; fin_cases x <;> [exact h0; exact h1]
  · right; refine RelIso.ext fun x ↦ ?_; fin_cases x <;> [exact h0; exact h1]
  · exact absurd (h0.trans h1.symm) hne

/-- Explicit `ℤ`-matrix form of `cycleCover6To3.fiberIncMatrix ℤ` (size `3 × 6`). -/
theorem fiberIncMatrix_cycleCover6To3_eq :
    cycleCover6To3.fiberIncMatrix ℤ =
      Matrix.of fun (w : Fin 3) (v : Fin 6) ↦
        if (w = 0 ∧ (v = 0 ∨ v = 3)) ∨ (w = 1 ∧ (v = 1 ∨ v = 4)) ∨
            (w = 2 ∧ (v = 2 ∨ v = 5))
        then (1 : ℤ) else 0 := by
  ext w v
  rw [WeakHom.fiberIncMatrix_apply, Matrix.of_apply]
  fin_cases w <;> fin_cases v <;> decide

/-- Explicit `ℤ`-matrix form of
`(cycleCover6To3.fiberIncMatrix ℤ)ᵀ * cycleCover6To3.fiberIncMatrix ℤ`. -/
theorem transpose_mul_fiberIncMatrix_cycleCover6To3_eq :
    (cycleCover6To3.fiberIncMatrix ℤ)ᵀ * cycleCover6To3.fiberIncMatrix ℤ =
      Matrix.of fun (v w : Fin 6) ↦
        if v = w ∨ (v = 0 ∧ w = 3) ∨ (v = 3 ∧ w = 0) ∨
            (v = 1 ∧ w = 4) ∨ (v = 4 ∧ w = 1) ∨
            (v = 2 ∧ w = 5) ∨ (v = 5 ∧ w = 2)
        then (1 : ℤ) else 0 := by
  ext v w
  rw [WeakHom.transpose_mul_fiberIncMatrix_apply, Matrix.of_apply]
  fin_cases v <;> fin_cases w <;> decide

/-- Explicit `ℤ`-matrix form of `pullbackMaskMatrix cycleCover6To3 moebiusLadder3Voltage 1 ℤ`. -/
theorem pullbackMaskMatrix_cycleCover6To3_one_eq :
    pullbackMaskMatrix cycleCover6To3 moebiusLadder3Voltage 1 ℤ =
      Matrix.of fun (i j : Fin 6) ↦
        if ¬ ((i.val % 3 = 0 ∧ j.val % 3 = 2) ∨ (i.val % 3 = 2 ∧ j.val % 3 = 0))
        then (1 : ℤ) else 0 := by
  ext i j
  rw [pullbackMaskMatrix_apply_one, Matrix.of_apply]
  by_cases h : (cycleGraph 3).Adj (cycleCover6To3 i) (cycleCover6To3 j)
  · have hstep : ∀ (a b : Fin 6) (hab : (cycleGraph 3).Adj (cycleCover6To3 a) (cycleCover6To3 b)),
        (if cycleCover6To3 a = cycleCover6To3 b then (1 : ℤ) else 0) +
            (if moebiusLadder3Voltage.toFun hab = 1 then 1 else 0) =
          if ¬ ((a.val % 3 = 0 ∧ b.val % 3 = 2) ∨ (a.val % 3 = 2 ∧ b.val % 3 = 0))
          then (1 : ℤ) else 0 := by
      decide
    rw [voltageBundleAdjMatrix_apply_of_adj _ _ _ h]
    exact hstep i j h
  · have hzero : ∀ a b : Fin 6, ¬ (cycleGraph 3).Adj (cycleCover6To3 a) (cycleCover6To3 b) →
        (if cycleCover6To3 a = cycleCover6To3 b then (1 : ℤ) else 0) + 0 =
          if ¬ ((a.val % 3 = 0 ∧ b.val % 3 = 2) ∨ (a.val % 3 = 2 ∧ b.val % 3 = 0))
          then (1 : ℤ) else 0 := by
      decide
    rw [voltageBundleAdjMatrix_apply_of_not_adj _ _ _ h]
    exact hzero i j h

/-- Explicit `ℤ`-matrix form of
`pullbackMaskMatrix cycleCover6To3 moebiusLadder3Voltage fin2SwapIso ℤ`. -/
theorem pullbackMaskMatrix_cycleCover6To3_swap_eq :
    pullbackMaskMatrix cycleCover6To3 moebiusLadder3Voltage fin2SwapIso ℤ =
      Matrix.of fun (i j : Fin 6) ↦
        if (i.val % 3 = 0 ∧ j.val % 3 = 2) ∨ (i.val % 3 = 2 ∧ j.val % 3 = 0)
        then (1 : ℤ) else 0 := by
  have hne : fin2SwapIso ≠ 1 := by decide
  ext i j
  rw [pullbackMaskMatrix_apply_of_ne_one cycleCover6To3 moebiusLadder3Voltage hne ℤ,
    Matrix.of_apply]
  by_cases h : (cycleGraph 3).Adj (cycleCover6To3 i) (cycleCover6To3 j)
  · have hstep : ∀ (a b : Fin 6) (hab : (cycleGraph 3).Adj (cycleCover6To3 a) (cycleCover6To3 b)),
        (if moebiusLadder3Voltage.toFun hab = fin2SwapIso then (1 : ℤ) else 0) =
          if (a.val % 3 = 0 ∧ b.val % 3 = 2) ∨ (a.val % 3 = 2 ∧ b.val % 3 = 0)
          then (1 : ℤ) else 0 := by
      decide
    rw [voltageBundleAdjMatrix_apply_of_adj _ _ _ h]
    exact hstep i j h
  · have hzero : ∀ a b : Fin 6, ¬ (cycleGraph 3).Adj (cycleCover6To3 a) (cycleCover6To3 b) →
        (0 : ℤ) =
          if (a.val % 3 = 0 ∧ b.val % 3 = 2) ∨ (a.val % 3 = 2 ∧ b.val % 3 = 0)
          then (1 : ℤ) else 0 := by
      decide
    rw [voltageBundleAdjMatrix_apply_of_not_adj _ _ _ h]
    exact hzero i j h

/-- Explicit `ℤ`-matrix verification of `(cycleGraph 6).adjMatrix ℤ ⊙ pullbackMaskMatrix
cycleCover6To3 moebiusLadder3Voltage 1 ℤ`. -/
theorem adjMatrix_hadamard_pullbackMaskMatrix_cycleCover6To3_one :
    (cycleGraph 6).adjMatrix ℤ ⊙
        pullbackMaskMatrix cycleCover6To3 moebiusLadder3Voltage 1 ℤ =
      Matrix.of fun (i j : Fin 6) ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
            (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
            (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
            (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
        then (1 : ℤ) else 0 := by
  rw [adjMatrix_hadamard_pullbackMaskMatrix]
  ext i j
  rw [voltageBundleAdjMatrix_apply, Matrix.of_apply]
  by_cases hij : (cycleGraph 6).Adj i j
  · simp only [hij, ↓reduceDIte, pullback_cycleCover6To3_moebiusLadder3Voltage_toFun hij]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | decide
  · simp only [hij, ↓reduceDIte]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd (by decide : (cycleGraph 6).Adj _ _) hij | decide

/-- Explicit `ℤ`-matrix verification of `(cycleGraph 6).adjMatrix ℤ ⊙ pullbackMaskMatrix
cycleCover6To3 moebiusLadder3Voltage fin2SwapIso ℤ`. -/
theorem adjMatrix_hadamard_pullbackMaskMatrix_cycleCover6To3_swap :
    (cycleGraph 6).adjMatrix ℤ ⊙
        pullbackMaskMatrix cycleCover6To3 moebiusLadder3Voltage fin2SwapIso ℤ =
      Matrix.of fun (i j : Fin 6) ↦
        if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
            (i = 5 ∧ j = 0) ∨ (i = 0 ∧ j = 5)
        then (1 : ℤ) else 0 := by
  rw [adjMatrix_hadamard_pullbackMaskMatrix]
  ext i j
  rw [voltageBundleAdjMatrix_apply, Matrix.of_apply]
  by_cases hij : (cycleGraph 6).Adj i j
  · simp only [hij, ↓reduceDIte, pullback_cycleCover6To3_moebiusLadder3Voltage_toFun hij]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | decide
  · simp only [hij, ↓reduceDIte]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd (by decide : (cycleGraph 6).Adj _ _) hij | decide

/-- Explicit `ℤ`-matrix verification of `adjMatrix_voltageProd_pullback` on
`C₆ ×_{p^* φ} K₂`. -/
theorem adjMatrix_voltageProd_pullback_cycleCover6To3_eq :
    (voltageProd (cycleGraph 6) (completeGraph (Fin 2))
        (moebiusLadder3Voltage.pullback cycleCover6To3)).adjMatrix ℤ =
      (Matrix.of fun (i j : Fin 6) ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
            (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
            (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
            (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
        then (1 : ℤ) else 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      (Matrix.of fun (i j : Fin 6) ↦
        if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
            (i = 5 ∧ j = 0) ∨ (i = 0 ∧ j = 5)
        then (1 : ℤ) else 0) ⊗ₖ (completeGraph (Fin 2)).adjMatrix ℤ +
      (1 : Matrix (Fin 6) (Fin 6) ℤ) ⊗ₖ (completeGraph (Fin 2)).adjMatrix ℤ := by
  rw [adjMatrix_voltageProd_pullback]
  have huniv : (Finset.univ : Finset (completeGraph (Fin 2) ≃g completeGraph (Fin 2))) =
      {1, fin2SwapIso} := by
    ext ψ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact aut_fin_two_eq ψ
  have hne : (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) ≠ fin2SwapIso := by
    intro h
    have h0 : (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) 0 = fin2SwapIso 0 :=
      congrArg (fun e ↦ e 0) h
    revert h0
    decide
  have hpermSwap :
      Equiv.Perm.permMatrix ℤ fin2SwapIso.toEquiv = (completeGraph (Fin 2)).adjMatrix ℤ := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [huniv, Finset.sum_pair hne, adjMatrix_hadamard_pullbackMaskMatrix_cycleCover6To3_one,
    adjMatrix_hadamard_pullbackMaskMatrix_cycleCover6To3_swap, hpermSwap]
  exact congrArg (· + _) (congrArg (· + _)
    (congrArg (_ ⊗ₖ ·) (Matrix.permMatrix_refl (n := Fin 2) (R := ℤ))))

/-- Since `Fin 6` and `Fin 3` have distinct cardinalities (`6 ≠ 3`), the inner identity matrix
added to `voltageBundleAdjMatrix (cycleGraph 3) moebiusLadder3Voltage 1 ℤ` between
`(cycleCover6To3.fiberIncMatrix ℤ)ᵀ` and `cycleCover6To3.fiberIncMatrix ℤ` must have size
`3 × 3` (`I_{|V_{Γ'}|}`) rather than `6 × 6` (`I_{|V_Γ|}`). -/
theorem card_fin_six_ne_card_fin_three :
    Fintype.card (Fin 6) ≠ Fintype.card (Fin 3) := by
  decide

end ConcreteMatrixExample

end Papers.arxiv_2507_14530
