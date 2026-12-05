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

public import Papers.arxiv_2507_14530.SubdirectBundles
public import Papers.arxiv_2507_14530.VoltageBundles

/-!
# Adjacency Matrices of Subdirect Products and Example 4.3

Formalization of Section 4.1 (*Adjacency matrix of the subdirect product of graph bundles*, lines
1120–1151, Theorem 4.8), concrete `ℤ`-matrix witnesses, and Example 4.3 / Figure 3
(lines 933–1035) of Yanga Bavuma, Francesco G. Russo, and Stefano Spessato,
*On the subdirect product of graph bundles* (`arXiv:2507.14530`), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Voltage product & Kronecker matrix formula**: `VoltageFn.prod`, `VoltageFn.prod_def`,
  `VoltageFn.prod_toFun_apply`, `bundleIsoSubdirectVoltageProd`,
  `subdirectVoltageProdVertexEquiv`, `voltageBundlePairAdjMatrix`,
  `adjMatrix_subdirect_voltageProd`, `subdirectBundleVertexEquiv`,
  `adjMatrix_subdirectGraph_reindex`, `IsGraphBundle.exists_adjMatrix_subdirect`.
- **Concrete matrix witness**: `adjMatrix_subdirect_moebiusLadder3Voltage_triv_eq`.
- **Figure 3 and Example 4.3**: `subdirM3FigGraph`,
  `subdirM3FigProj`, `bundleIsoSubdirectMoebiusLadder62SubdirM3Fig`,
  `bundleEquiv_subdirect_moebiusLadder62_subdirM3Fig`, `isGraphBundle_subdirM3FigGraph`,
  `isTrivialBundle_subdirM3FigGraph`, `card_bundle_cycle3_k2_boxProd_k2_eq_twelve`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`):
- Example 4.3 and Figure 3 (, lines 933–1035):
  `subdirM3FigGraph`, `subdirM3FigProj`, `bundleIsoSubdirectMoebiusLadder62SubdirM3Fig`,
  `isGraphBundle_subdirM3FigGraph`, `card_bundle_cycle3_k2_boxProd_k2_eq_twelve`.
- Section 4.1, Theorem 4.8, Equation (4.17) (lines 1120–1151):
  `VoltageFn.prod`, `bundleIsoSubdirectVoltageProd`, `voltageBundlePairAdjMatrix` (supported on
  `Γ.Adj v w` with `φ₁.toFun h = ψ₁ ∧ φ₂.toFun h = ψ₂`), `adjMatrix_subdirect_voltageProd` (under
  finiteness `[Fintype (F₁ ≃g F₁)] [Fintype (F₂ ≃g F₂)]`),
  `IsGraphBundle.exists_adjMatrix_subdirect`, and
  `adjMatrix_subdirect_moebiusLadder3Voltage_triv_eq` (line 1124 writes `(\sigma_v, \sigma_w)`
  for fiber trivializations at `v`).

## Formalization notes

In `main.tex` (`arXiv:2507.14530`), Example 4.3 (preceding Lemma 4.4,
line 934) pairs `(M_3, q, C_3)` (base `C_3`) with `(C_6 \square K_2, r, C_6)` (base `C_6`) and
claims `(M_3 \boxplus (C_6 \square K_2), (q, r), C_3)` is a `(K_2 \square K_2)`-bundle over `C_3`
depicted in Figure 3 (caption `M_6 \boxplus (C_6 \square K_2)`, line 1033). Any
`(K_2 \square K_2)`-graph bundle over `C_3` has `12` vertices
(`card_bundle_cycle3_k2_boxProd_k2_eq_twelve`), whereas Figure 3 (`subdirM3FigGraph`) has `24`
vertices (`12 ≠ 24`) over `C_6` with twists across `2 ↔ 3` and `5 ↔ 6`, matching the subdirect
product of the pullback `moebiusLadder62` (`≃ p^* M_3`) and `C_6 \square K_2` over `C_6`
(`bundleIsoSubdirectMoebiusLadder62SubdirM3Fig`).
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_14530

open SimpleGraph
open scoped Papers.arxiv_2507_14530

/-! ### 1. Voltage Product and Adjacency Matrix of the Subdirect Product -/

section VoltageAndAdjMatrix

variable {V_Γ V_F₁ V_F₂ : Type*}
  {Γ : SimpleGraph V_Γ} {F₁ : SimpleGraph V_F₁} {F₂ : SimpleGraph V_F₂}

/-- Product `(F₁ □ F₂)`-voltage function `φ₁.prod φ₂` on `Γ` induced by `φ₁ : VoltageFn Γ F₁`
and `φ₂ : VoltageFn Γ F₂`, mapping each oriented edge `h` to the product automorphism
of `F₁ □ F₂`. -/
def VoltageFn.prod (φ₁ : VoltageFn Γ F₁) (φ₂ : VoltageFn Γ F₂) : VoltageFn Γ (F₁ □ F₂) where
  toFun h :=
    { toEquiv := (φ₁.toFun h).toEquiv.prodCongr (φ₂.toFun h).toEquiv
      map_rel_iff' := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        simp [boxProd_adj, (φ₁.toFun h).map_rel_iff, (φ₂.toFun h).map_rel_iff] }
  symm' h := RelIso.ext fun (f₁, f₂) ↦
    Prod.ext (DFunLike.congr_fun (φ₁.symm h) f₁) (DFunLike.congr_fun (φ₂.symm h) f₂)

/-- Definitional expansion of `VoltageFn.prod`. -/
theorem VoltageFn.prod_def (φ₁ : VoltageFn Γ F₁) (φ₂ : VoltageFn Γ F₂)
    {v w : V_Γ} (h : Γ.Adj v w) :
    ((φ₁.prod φ₂).toFun h).toEquiv = (φ₁.toFun h).toEquiv.prodCongr (φ₂.toFun h).toEquiv :=
  rfl

@[simp, grind =]
theorem VoltageFn.prod_toFun_apply (φ₁ : VoltageFn Γ F₁) (φ₂ : VoltageFn Γ F₂)
    {v w : V_Γ} (h : Γ.Adj v w) (x : V_F₁ × V_F₂) :
    (φ₁.prod φ₂).toFun h x = (φ₁.toFun h x.1, φ₂.toFun h x.2) :=
  rfl

section VoltageSubdirectIso

variable (Γ : SimpleGraph V_Γ) (φ₁ : VoltageFn Γ F₁) (φ₂ : VoltageFn Γ F₂)

/-- Explicit bundle isomorphism identifying the subdirect product of two voltage bundles
`voltageProd Γ F₁ φ₁` and `voltageProd Γ F₂ φ₂` with `voltageProd Γ (F₁ □ F₂) (φ₁.prod φ₂)`. -/
def bundleIsoSubdirectVoltageProd :
    BundleIso
      (subdirectGraph (voltageProd Γ F₁ φ₁) (voltageProj Γ F₁ φ₁)
        (voltageProd Γ F₂ φ₂) (voltageProj Γ F₂ φ₂))
      (subdirectProj (voltageProj Γ F₁ φ₁) (voltageProj Γ F₂ φ₂))
      (voltageProd Γ (F₁ □ F₂) (φ₁.prod φ₂))
      (voltageProj Γ (F₁ □ F₂) (φ₁.prod φ₂)) where
  toIso :=
    { toFun := fun u ↦ (u.1.1.1, (u.1.1.2, u.1.2.2))
      invFun := fun x ↦ ⟨((x.1, x.2.1), (x.1, x.2.2)), rfl⟩
      left_inv := fun u ↦ Subtype.ext (Prod.ext rfl (Prod.ext u.2 rfl))
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : a.1.1.1 = a.1.2.1 := a.2; have hb : b.1.1.1 = b.1.2.1 := b.2
        dsimp only [Equiv.coe_fn_mk]
        by_cases hvw : a.1.1.1 = b.1.1.1
        · have hvw₂ : a.1.2.1 = b.1.2.1 := ha.symm.trans (hvw.trans hb)
          rw [voltageProd_adj_of_fst_eq (x := (a.1.1.1, (a.1.1.2, a.1.2.2)))
            (y := (b.1.1.1, (b.1.1.2, b.1.2.2))) hvw, boxProd_adj, subdirectGraph_adj_iff_cases]
          have hirr : ¬ Γ.Adj (voltageProj Γ F₁ φ₁ a.1.1) (voltageProj Γ F₁ φ₁ b.1.1) := by
            rw [voltageProj_apply, voltageProj_apply, hvw]; exact Γ.loopless.irrefl _
          have hx₁ : a.1.1 = b.1.1 ↔ a.1.1.2 = b.1.1.2 := by simp [Prod.ext_iff, hvw]
          have hx₂ : a.1.2 = b.1.2 ↔ a.1.2.2 = b.1.2.2 := by simp [Prod.ext_iff, hvw₂]
          simp only [hirr, and_false, or_false, voltageProd_adj_of_fst_eq hvw,
            voltageProd_adj_of_fst_eq hvw₂, hx₁, hx₂]
          exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩),
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩)⟩
        · have hvw₂ : a.1.2.1 ≠ b.1.2.1 := fun h ↦ hvw (ha.trans (h.trans hb.symm))
          rw [voltageProd_adj_of_fst_ne (x := (a.1.1.1, (a.1.1.2, a.1.2.2)))
            (y := (b.1.1.1, (b.1.1.2, b.1.2.2))) hvw, subdirectGraph_adj_iff_cases]
          have hne₁ : a.1.1 ≠ b.1.1 := fun h ↦ hvw (congrArg Prod.fst h)
          have hne₂ : a.1.2 ≠ b.1.2 := fun h ↦ hvw₂ (congrArg Prod.fst h)
          simp only [hne₁, hne₂, false_and, and_false, false_or, voltageProj_apply,
            voltageProd_adj_of_fst_ne hvw, voltageProd_adj_of_fst_ne hvw₂]
          have hcongr : ∀ {u₁ u₂ v₁ v₂ : V_Γ} (_ : u₁ = u₂) (_ : v₁ = v₂)
              (h : Γ.Adj u₁ v₁) (h' : Γ.Adj u₂ v₂), φ₂.toFun h = φ₂.toFun h' := by
            rintro _ _ _ _ rfl rfl h h'; rfl
          exact ⟨fun ⟨hΓ, hf⟩ ↦
              let h₁ : Γ.Adj a.1.2.1 b.1.2.1 := by rw [← ha, ← hb]; exact hΓ
              ⟨⟨hΓ, congrArg Prod.fst hf⟩,
                ⟨h₁, (congrArg Prod.snd hf).trans (congrArg (· a.1.2.2) (hcongr ha hb hΓ h₁))⟩,
                hΓ⟩,
            fun ⟨⟨_, hf₁⟩, ⟨h₂, hf₂⟩, hΓ⟩ ↦ ⟨hΓ, Prod.ext hf₁ (hf₂.trans
              (congrArg (· a.1.2.2) (hcongr ha.symm hb.symm h₂ hΓ)))⟩⟩ }
  proj_comp := fun _ ↦ rfl

theorem bundleIsoSubdirectVoltageProd_apply
    (u : {xy : (V_Γ × V_F₁) × (V_Γ × V_F₂) //
      voltageProj Γ F₁ φ₁ xy.1 = voltageProj Γ F₂ φ₂ xy.2}) :
    bundleIsoSubdirectVoltageProd Γ φ₁ φ₂ u = (u.1.1.1, (u.1.1.2, u.1.2.2)) := rfl

theorem bundleIsoSubdirectVoltageProd_symm_apply (x : V_Γ × (V_F₁ × V_F₂)) :
    ((bundleIsoSubdirectVoltageProd Γ φ₁ φ₂).symm x).1 = ((x.1, x.2.1), (x.1, x.2.2)) := rfl

/-- Vertex bijection from the subdirect product of two voltage bundles onto
`(V_Γ × V_F₁) × V_F₂`, matching the left-associative Kronecker block ordering. -/
def subdirectVoltageProdVertexEquiv :
    {xy : (V_Γ × V_F₁) × (V_Γ × V_F₂) //
      voltageProj Γ F₁ φ₁ xy.1 = voltageProj Γ F₂ φ₂ xy.2} ≃ (V_Γ × V_F₁) × V_F₂ :=
  (bundleIsoSubdirectVoltageProd Γ φ₁ φ₂).toIso.toEquiv.trans (Equiv.prodAssoc V_Γ V_F₁ V_F₂).symm

/-- Definitional expansion of `subdirectVoltageProdVertexEquiv`. -/
theorem subdirectVoltageProdVertexEquiv_def
    (u : {xy : (V_Γ × V_F₁) × (V_Γ × V_F₂) //
      voltageProj Γ F₁ φ₁ xy.1 = voltageProj Γ F₂ φ₂ xy.2}) :
    subdirectVoltageProdVertexEquiv Γ φ₁ φ₂ u = ((u.1.1.1, u.1.1.2), u.1.2.2) := rfl

@[grind =]
theorem subdirectVoltageProdVertexEquiv_apply
    (u : {xy : (V_Γ × V_F₁) × (V_Γ × V_F₂) //
      voltageProj Γ F₁ φ₁ xy.1 = voltageProj Γ F₂ φ₂ xy.2}) :
    subdirectVoltageProdVertexEquiv Γ φ₁ φ₂ u = ((u.1.1.1, u.1.1.2), u.1.2.2) := rfl

@[grind =]
theorem subdirectVoltageProdVertexEquiv_symm_apply (x : (V_Γ × V_F₁) × V_F₂) :
    ((subdirectVoltageProdVertexEquiv Γ φ₁ φ₂).symm x).1 = ((x.1.1, x.1.2), (x.1.1, x.2)) := rfl

end VoltageSubdirectIso

section PairAdjMatrix

variable (Γ : SimpleGraph V_Γ) (φ₁ : VoltageFn Γ F₁) (φ₂ : VoltageFn Γ F₂)
  (ψ₁ : F₁ ≃g F₁) (ψ₂ : F₂ ≃g F₂) (R : Type*) [Zero R] [One R]

/-- The **pair voltage adjacency matrix** `voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R` of two
voltage functions `φ₁ : VoltageFn Γ F₁` and `φ₂ : VoltageFn Γ F₂`: entry `(v, w)` is `1` if
`∃ h : Γ.Adj v w, φ₁.toFun h = ψ₁ ∧ φ₂.toFun h = ψ₂` and `0` otherwise. -/
noncomputable def voltageBundlePairAdjMatrix : Matrix V_Γ V_Γ R :=
  Matrix.of fun v w ↦ by
    classical exact if ∃ h : Γ.Adj v w, φ₁.toFun h = ψ₁ ∧ φ₂.toFun h = ψ₂ then 1 else 0

/-- Definitional expansion of `voltageBundlePairAdjMatrix`. -/
theorem voltageBundlePairAdjMatrix_def :
    voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R = Matrix.of fun v w ↦ by
      classical exact if ∃ h : Γ.Adj v w, φ₁.toFun h = ψ₁ ∧ φ₂.toFun h = ψ₂ then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `voltageBundlePairAdjMatrix` with decidable adjacency and
automorphism equalities. -/
theorem voltageBundlePairAdjMatrix_apply [DecidableRel Γ.Adj]
    [DecidableEq (F₁ ≃g F₁)] [DecidableEq (F₂ ≃g F₂)] (v w : V_Γ) :
    voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R v w =
      if h : Γ.Adj v w then (if φ₁.toFun h = ψ₁ ∧ φ₂.toFun h = ψ₂ then 1 else 0) else 0 := by
  classical rw [voltageBundlePairAdjMatrix_def, Matrix.of_apply]
  by_cases hvw : Γ.Adj v w <;> simp [hvw]

/-- Entrywise evaluation of `voltageBundlePairAdjMatrix` on an adjacent pair `hvw : Γ.Adj v w`. -/
theorem voltageBundlePairAdjMatrix_apply_of_adj
    [DecidableEq (F₁ ≃g F₁)] [DecidableEq (F₂ ≃g F₂)] {v w : V_Γ} (hvw : Γ.Adj v w) :
    voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R v w =
      if φ₁.toFun hvw = ψ₁ ∧ φ₂.toFun hvw = ψ₂ then 1 else 0 := by
  classical rw [voltageBundlePairAdjMatrix_def, Matrix.of_apply]
  by_cases heq : φ₁.toFun hvw = ψ₁ ∧ φ₂.toFun hvw = ψ₂ <;> simp [hvw, heq]

/-- Entrywise evaluation of `voltageBundlePairAdjMatrix` on a non-adjacent pair gives `0`. -/
theorem voltageBundlePairAdjMatrix_apply_of_not_adj {v w : V_Γ} (hn : ¬ Γ.Adj v w) :
    voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R v w = 0 := by
  classical rw [voltageBundlePairAdjMatrix_def, Matrix.of_apply]; simp [hn]

end PairAdjMatrix

/-- **Adjacency matrix of the subdirect product of voltage graph bundles**: over any semiring
`R`, reindexing the adjacency matrix of
`subdirectGraph (voltageProd Γ F₁ φ₁) _ (voltageProd Γ F₂ φ₂) _` onto `(V_Γ × V_F₁) × V_F₂`
gives the double Kronecker sum over `Aut(F₁) × Aut(F₂)` plus `I ⊗ A_{F₁} ⊗ I` and
`I ⊗ I ⊗ A_{F₂}`. -/
theorem adjMatrix_subdirect_voltageProd [DecidableEq V_Γ] [DecidableEq V_F₁] [DecidableEq V_F₂]
    (Γ : SimpleGraph V_Γ) (F₁ : SimpleGraph V_F₁) (F₂ : SimpleGraph V_F₂)
    [Fintype (F₁ ≃g F₁)] [Fintype (F₂ ≃g F₂)]
    (φ₁ : VoltageFn Γ F₁) (φ₂ : VoltageFn Γ F₂)
    (R : Type*) [Semiring R] [DecidableRel Γ.Adj] [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] :
    ((subdirectGraph (voltageProd Γ F₁ φ₁) (voltageProj Γ F₁ φ₁)
        (voltageProd Γ F₂ φ₂) (voltageProj Γ F₂ φ₂)).adjMatrix R).reindex
        (subdirectVoltageProdVertexEquiv Γ φ₁ φ₂) (subdirectVoltageProdVertexEquiv Γ φ₁ φ₂) =
      (∑ ψ₁ : F₁ ≃g F₁, ∑ ψ₂ : F₂ ≃g F₂,
        (voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R ⊗ₖ
          Equiv.Perm.permMatrix R ψ₁.toEquiv) ⊗ₖ
          Equiv.Perm.permMatrix R ψ₂.toEquiv) +
      ((1 : Matrix V_Γ V_Γ R) ⊗ₖ F₁.adjMatrix R) ⊗ₖ (1 : Matrix V_F₂ V_F₂ R) +
      ((1 : Matrix V_Γ V_Γ R) ⊗ₖ (1 : Matrix V_F₁ V_F₁ R)) ⊗ₖ F₂.adjMatrix R := by
  classical
  ext ⟨⟨v, f₁⟩, f₂⟩ ⟨⟨w, g₁⟩, g₂⟩
  have hadj : (subdirectGraph (voltageProd Γ F₁ φ₁) (voltageProj Γ F₁ φ₁)
      (voltageProd Γ F₂ φ₂) (voltageProj Γ F₂ φ₂)).Adj
        ((subdirectVoltageProdVertexEquiv Γ φ₁ φ₂).symm ((v, f₁), f₂))
        ((subdirectVoltageProdVertexEquiv Γ φ₁ φ₂).symm ((w, g₁), g₂)) ↔
      (voltageProd Γ (F₁ □ F₂) (φ₁.prod φ₂)).Adj (v, (f₁, f₂)) (w, (g₁, g₂)) :=
    (bundleIsoSubdirectVoltageProd Γ φ₁ φ₂).toIso.symm.map_adj_iff
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply, hadj, voltageProd_adj]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.one_apply,
    adjMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, VoltageFn.prod_toFun_apply, boxProd_adj, Prod.mk.injEq]
  by_cases hvw : Γ.Adj v w
  · have hne : v ≠ w := Γ.ne_of_adj hvw
    have hsum : (∑ ψ₁ : F₁ ≃g F₁, ∑ ψ₂ : F₂ ≃g F₂,
        voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R v w *
          (if ψ₁.toEquiv f₁ = g₁ then (1 : R) else 0) *
          (if ψ₂.toEquiv f₂ = g₂ then (1 : R) else 0)) =
        if φ₁.toFun hvw f₁ = g₁ ∧ φ₂.toFun hvw f₂ = g₂ then 1 else 0 := by
      rw [Finset.sum_eq_single (φ₁.toFun hvw)]
      · rw [Finset.sum_eq_single (φ₂.toFun hvw)]
        · simp only [voltageBundlePairAdjMatrix_apply_of_adj _ _ _ _ _ _ hvw, mul_ite]
          by_cases h1 : φ₁.toFun hvw f₁ = g₁ <;> by_cases h2 : φ₂.toFun hvw f₂ = g₂ <;>
            simp [h1, h2]
        · intro _ _ hψ₂; simp [voltageBundlePairAdjMatrix_apply_of_adj _ _ _ _ _ _ hvw, hψ₂.symm]
        · intro hmem; exact absurd (Finset.mem_univ (φ₂.toFun hvw)) hmem
      · intro _ _ hψ₁; exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [voltageBundlePairAdjMatrix_apply_of_adj _ _ _ _ _ _ hvw, hψ₁.symm]
      · intro hmem; exact absurd (Finset.mem_univ (φ₁.toFun hvw)) hmem
    simp only [hne, ↓reduceIte, zero_mul, add_zero, false_and, or_false]; rw [hsum]
    by_cases hf : g₁ = φ₁.toFun hvw f₁ ∧ g₂ = φ₂.toFun hvw f₂
    · simp [hf, hvw]
    · have hf' : ¬ (φ₁.toFun hvw f₁ = g₁ ∧ φ₂.toFun hvw f₂ = g₂) := fun ⟨h1, h2⟩ ↦
        hf ⟨h1.symm, h2.symm⟩
      simp [hf, hf']
  · have hsum : (∑ ψ₁ : F₁ ≃g F₁, ∑ ψ₂ : F₂ ≃g F₂,
        voltageBundlePairAdjMatrix Γ φ₁ φ₂ ψ₁ ψ₂ R v w *
          (if ψ₁.toEquiv f₁ = g₁ then (1 : R) else 0) *
          (if ψ₂.toEquiv f₂ = g₂ then (1 : R) else 0)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [voltageBundlePairAdjMatrix_apply_of_not_adj _ _ _ _ _ _ hvw, zero_mul, zero_mul]
    rw [hsum, zero_add]
    by_cases hveq : v = w
    · subst hveq; simp only [hvw, IsEmpty.exists_iff, true_and, false_or, ↓reduceIte, one_mul]
      by_cases hf₁ : F₁.Adj f₁ g₁
      · have hne₁ : f₁ ≠ g₁ := F₁.ne_of_adj hf₁; by_cases hf₂ : f₂ = g₂ <;> simp [hf₁, hne₁, hf₂]
      · by_cases hf₁eq : f₁ = g₁
        · subst hf₁eq; by_cases hf₂ : F₂.Adj f₂ g₂ <;> simp [hf₂]
        · simp [hf₁, hf₁eq]
    · simp only [hvw, IsEmpty.exists_iff, hveq, false_and, or_self, ↓reduceIte, zero_mul, add_zero]

section GeneralBundleEquiv

variable {V_X₁ V_X₂ : Type*} {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂}
  (p₁ : WeakHom X₁ Γ) (p₂ : WeakHom X₂ Γ)
  (σ₁ : ∀ v : V_Γ, p₁.fiberGraph v ≃g F₁) (σ₂ : ∀ v : V_Γ, p₂.fiberGraph v ≃g F₂)

/-- Vertex equivalence from the subdirect product of two bundles `(X₁, p₁, Γ)` and `(X₂, p₂, Γ)`
onto `(V_Γ × V_F₁) × V_F₂` induced by fiber trivializations `σ₁` and `σ₂`. -/
def subdirectBundleVertexEquiv :
    {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2} ≃ (V_Γ × V_F₁) × V_F₂ where
  toFun u := ((p₁ u.1.1, σ₁ (p₁ u.1.1) ⟨u.1.1, rfl⟩), σ₂ (p₂ u.1.2) ⟨u.1.2, rfl⟩)
  invFun x :=
    ⟨(((σ₁ x.1.1).symm x.1.2).1, ((σ₂ x.1.1).symm x.2).1),
      ((σ₁ x.1.1).symm x.1.2).2.trans ((σ₂ x.1.1).symm x.2).2.symm⟩
  left_inv u := Subtype.ext (Prod.ext
    (congrArg Subtype.val ((σ₁ (p₁ u.1.1)).symm_apply_apply ⟨u.1.1, rfl⟩))
    (by
      have hcongr : ∀ {a b : V_Γ} (_ : a = b) (x : p₂ ⁻¹' {a}) (y : p₂ ⁻¹' {b}),
          x.1 = y.1 → ((σ₂ a).symm (σ₂ b y)).1 = x.1 := by
        rintro _ _ rfl x y hxy; rw [Subtype.ext hxy]
        exact congrArg Subtype.val ((σ₂ _).symm_apply_apply y)
      exact hcongr u.2 ⟨u.1.2, u.2.symm⟩ ⟨u.1.2, rfl⟩ rfl))
  right_inv x := by
    dsimp only; let y₁ := (σ₁ x.1.1).symm x.1.2; let y₂ := (σ₂ x.1.1).symm x.2
    have hcongr₁ : ∀ {a b : V_Γ} (h : a = b) (z₁ : p₁ ⁻¹' {a}) (z₂ : p₁ ⁻¹' {b}),
        z₁.1 = z₂.1 → σ₁ a z₁ = σ₁ b z₂ := by
      rintro _ _ rfl _ _ hz; exact congrArg (σ₁ _) (Subtype.ext hz)
    have hcongr₂ : ∀ {a b : V_Γ} (h : a = b) (z₁ : p₂ ⁻¹' {a}) (z₂ : p₂ ⁻¹' {b}),
        z₁.1 = z₂.1 → σ₂ a z₁ = σ₂ b z₂ := by
      rintro _ _ rfl _ _ hz; exact congrArg (σ₂ _) (Subtype.ext hz)
    refine Prod.ext (Prod.ext y₁.2 ?_) ?_
    · rw [hcongr₁ y₁.2 ⟨y₁.1, rfl⟩ y₁ rfl]; exact (σ₁ x.1.1).apply_symm_apply x.1.2
    · rw [hcongr₂ y₂.2 ⟨y₂.1, rfl⟩ y₂ rfl]; exact (σ₂ x.1.1).apply_symm_apply x.2

/-- Definitional expansion of `subdirectBundleVertexEquiv`. -/
theorem subdirectBundleVertexEquiv_def (u : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂ u =
      ((p₁ u.1.1, σ₁ (p₁ u.1.1) ⟨u.1.1, rfl⟩), σ₂ (p₂ u.1.2) ⟨u.1.2, rfl⟩) := rfl

@[simp, grind =]
theorem subdirectBundleVertexEquiv_apply
    (u : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂ u =
      ((p₁ u.1.1, σ₁ (p₁ u.1.1) ⟨u.1.1, rfl⟩), σ₂ (p₂ u.1.2) ⟨u.1.2, rfl⟩) := rfl

@[simp, grind =]
theorem subdirectBundleVertexEquiv_symm_apply (x : (V_Γ × V_F₁) × V_F₂) :
    ((subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂).symm x).1 =
      (((σ₁ x.1.1).symm x.1.2).1, ((σ₂ x.1.1).symm x.2).1) := rfl

end GeneralBundleEquiv

section GeneralBundleMatrix

variable {V_X₁ V_X₂ : Type*} {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂}
  [DecidableEq V_Γ] [DecidableEq V_F₁] [DecidableEq V_F₂] [DecidableEq V_X₁] [DecidableEq V_X₂]
  [DecidableRel Γ.Adj] [DecidableRel X₁.Adj] [DecidableRel X₂.Adj]
  {p₁ : WeakHom X₁ Γ} {p₂ : WeakHom X₂ Γ}

/-- Kronecker decomposition of the adjacency matrix of an arbitrary subdirect product
`subdirectGraph X₁ p₁ X₂ p₂` with respect to explicit fiber trivializations `σ₁, σ₂`. -/
theorem adjMatrix_subdirectGraph_reindex
    (F₁ : SimpleGraph V_F₁) (F₂ : SimpleGraph V_F₂)
    [Fintype (F₁ ≃g F₁)] [Fintype (F₂ ≃g F₂)] [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hB₁ : IsGraphBundle F₁ X₁ Γ p₁) (hB₂ : IsGraphBundle F₂ X₂ Γ p₂)
    (σ₁ : ∀ v : V_Γ, p₁.fiberGraph v ≃g F₁) (σ₂ : ∀ v : V_Γ, p₂.fiberGraph v ≃g F₂)
    (R : Type*) [Semiring R] :
    ((subdirectGraph X₁ p₁ X₂ p₂).adjMatrix R).reindex
        (subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂) (subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂) =
      (∑ ψ₁ : F₁ ≃g F₁, ∑ ψ₂ : F₂ ≃g F₂,
        (voltageBundlePairAdjMatrix Γ (voltageFnOfBundle hB₁ σ₁)
            (voltageFnOfBundle hB₂ σ₂) ψ₁ ψ₂ R ⊗ₖ
          Equiv.Perm.permMatrix R ψ₁.toEquiv) ⊗ₖ
          Equiv.Perm.permMatrix R ψ₂.toEquiv) +
      ((1 : Matrix V_Γ V_Γ R) ⊗ₖ F₁.adjMatrix R) ⊗ₖ (1 : Matrix V_F₂ V_F₂ R) +
      ((1 : Matrix V_Γ V_Γ R) ⊗ₖ (1 : Matrix V_F₁ V_F₁ R)) ⊗ₖ F₂.adjMatrix R := by
  classical
  let φ₁ := voltageFnOfBundle hB₁ σ₁; let φ₂ := voltageFnOfBundle hB₂ σ₂
  let Φ := (bundleIsoVoltageProd hB₁ σ₁).subdirectProd (bundleIsoVoltageProd hB₂ σ₂)
  have heq : subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂ =
      Φ.toIso.toEquiv.trans (subdirectVoltageProdVertexEquiv Γ φ₁ φ₂) := Equiv.ext fun u ↦ by
    change ((p₁ u.1.1, σ₁ (p₁ u.1.1) ⟨u.1.1, rfl⟩), σ₂ (p₂ u.1.2) ⟨u.1.2, rfl⟩) =
      (((Φ u).1.1.1, (Φ u).1.1.2), (Φ u).1.2.2)
    rw [BundleIso.subdirectProd_apply, bundleIsoVoltageProd_apply, bundleIsoVoltageProd_apply]
  rw [heq, ← Matrix.reindex_trans, Equiv.trans_apply]
  change ((Matrix.reindex Φ.toIso Φ.toIso) ((subdirectGraph X₁ p₁ X₂ p₂).adjMatrix R)).reindex
    (subdirectVoltageProdVertexEquiv Γ φ₁ φ₂) (subdirectVoltageProdVertexEquiv Γ φ₁ φ₂) = _
  rw [Φ.toIso.reindex_adjMatrix R]; exact adjMatrix_subdirect_voltageProd Γ F₁ F₂ φ₁ φ₂ R

/-- Existence of fiber trivializations realizing the Kronecker decomposition
 for any two graph bundles `(X₁, p₁, Γ)` and `(X₂, p₂, Γ)`. -/
theorem IsGraphBundle.exists_adjMatrix_subdirect
    (F₁ : SimpleGraph V_F₁) (F₂ : SimpleGraph V_F₂)
    [Fintype (F₁ ≃g F₁)] [Fintype (F₂ ≃g F₂)] [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hB₁ : IsGraphBundle F₁ X₁ Γ p₁) (hB₂ : IsGraphBundle F₂ X₂ Γ p₂)
    (R : Type*) [Semiring R] :
    ∃ (σ₁ : ∀ v : V_Γ, p₁.fiberGraph v ≃g F₁) (σ₂ : ∀ v : V_Γ, p₂.fiberGraph v ≃g F₂),
      ((subdirectGraph X₁ p₁ X₂ p₂).adjMatrix R).reindex
          (subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂) (subdirectBundleVertexEquiv p₁ p₂ σ₁ σ₂) =
        (∑ ψ₁ : F₁ ≃g F₁, ∑ ψ₂ : F₂ ≃g F₂,
          (voltageBundlePairAdjMatrix Γ (voltageFnOfBundle hB₁ σ₁)
              (voltageFnOfBundle hB₂ σ₂) ψ₁ ψ₂ R ⊗ₖ
            Equiv.Perm.permMatrix R ψ₁.toEquiv) ⊗ₖ
            Equiv.Perm.permMatrix R ψ₂.toEquiv) +
        ((1 : Matrix V_Γ V_Γ R) ⊗ₖ F₁.adjMatrix R) ⊗ₖ (1 : Matrix V_F₂ V_F₂ R) +
        ((1 : Matrix V_Γ V_Γ R) ⊗ₖ (1 : Matrix V_F₁ V_F₁ R)) ⊗ₖ F₂.adjMatrix R :=
  ⟨fun v ↦ Classical.choice (hB₁.nonempty_fiberIso v),
   fun v ↦ Classical.choice (hB₂.nonempty_fiberIso v),
   adjMatrix_subdirectGraph_reindex F₁ F₂ hB₁ hB₂ _ _ R⟩

end GeneralBundleMatrix

end VoltageAndAdjMatrix

/-! ### 2. Concrete Matrix Witness on Möbius Ladder and Trivial Bundle -/

section ConcreteWitness

private lemma aut_completeGraph_fin_two_eq (ψ : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) :
    ψ = 1 ∨ ψ = fin2SwapIso := by
  have hne : ψ 0 ≠ ψ 1 := ψ.injective.ne (by decide)
  generalize h0 : ψ 0 = a; generalize h1 : ψ 1 = b
  fin_cases a <;> fin_cases b
  · exact absurd (h0.trans h1.symm) hne
  · left; refine RelIso.ext fun x ↦ ?_; fin_cases x <;> [exact h0; exact h1]
  · right; refine RelIso.ext fun x ↦ ?_; fin_cases x <;> [exact h0; exact h1]
  · exact absurd (h0.trans h1.symm) hne

/-- Concrete witness for  over `ℤ` on the subdirect product of
`moebiusLadder3Voltage` and `VoltageFn.triv (cycleGraph 3) (completeGraph (Fin 2))`. -/
theorem adjMatrix_subdirect_moebiusLadder3Voltage_triv_eq :
    let Γ := cycleGraph 3
    let K₂ := completeGraph (Fin 2)
    let φ₁ := moebiusLadder3Voltage
    let φ₂ := VoltageFn.triv Γ K₂
    ((subdirectGraph (voltageProd Γ K₂ φ₁) (voltageProj Γ K₂ φ₁)
        (voltageProd Γ K₂ φ₂) (voltageProj Γ K₂ φ₂)).adjMatrix ℤ).reindex
        (subdirectVoltageProdVertexEquiv Γ φ₁ φ₂) (subdirectVoltageProdVertexEquiv Γ φ₁ φ₂) =
      ((Matrix.of fun i j : Fin 3 ↦
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
          then (1 : ℤ) else 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      ((Matrix.of fun i j : Fin 3 ↦
          if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 : ℤ) else 0) ⊗ₖ
            Equiv.Perm.permMatrix ℤ fin2SwapIso.toEquiv) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      ((1 : Matrix (Fin 3) (Fin 3) ℤ) ⊗ₖ K₂.adjMatrix ℤ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      ((1 : Matrix (Fin 3) (Fin 3) ℤ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) ⊗ₖ K₂.adjMatrix ℤ := by
  dsimp only; rw [adjMatrix_subdirect_voltageProd]
  have huniv : (Finset.univ : Finset (completeGraph (Fin 2) ≃g completeGraph (Fin 2))) =
      {1, fin2SwapIso} := by
    ext ψ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact aut_completeGraph_fin_two_eq ψ
  have hne : (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) ≠ fin2SwapIso := by
    intro h; have h0 : (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) 0 = fin2SwapIso 0 :=
      congrArg (fun e ↦ e 0) h; revert h0; decide
  have h11 : voltageBundlePairAdjMatrix (cycleGraph 3) moebiusLadder3Voltage
      (VoltageFn.triv (cycleGraph 3) (completeGraph (Fin 2))) 1 1 ℤ =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        then (1 : ℤ) else 0 := by
    ext i j; rw [voltageBundlePairAdjMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  have h21 : voltageBundlePairAdjMatrix (cycleGraph 3) moebiusLadder3Voltage
      (VoltageFn.triv (cycleGraph 3) (completeGraph (Fin 2))) fin2SwapIso 1 ℤ =
      Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 : ℤ) else 0 := by
    ext i j; rw [voltageBundlePairAdjMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  have h12 : voltageBundlePairAdjMatrix (cycleGraph 3) moebiusLadder3Voltage
      (VoltageFn.triv (cycleGraph 3) (completeGraph (Fin 2))) 1 fin2SwapIso ℤ = 0 := by
    ext i j; rw [voltageBundlePairAdjMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  have h22 : voltageBundlePairAdjMatrix (cycleGraph 3) moebiusLadder3Voltage
      (VoltageFn.triv (cycleGraph 3) (completeGraph (Fin 2))) fin2SwapIso fin2SwapIso ℤ = 0 := by
    ext i j; rw [voltageBundlePairAdjMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  have hperm1 : Equiv.Perm.permMatrix ℤ
      (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)).toEquiv = 1 := Matrix.permMatrix_refl
  simp only [huniv, Finset.sum_pair hne, h11, h21, h12, h22, Matrix.zero_kronecker,
    add_zero, hperm1]

end ConcreteWitness

/-! ### 3. Example 4.3 and Figure 3 (`M₆ ⊞ (C₆ □ K₂)`) -/

section SubdirM3Figure

/-- Directed edges of `subdirM3FigGraph` matching Figure 3 (`main.tex` lines 971–1029). -/
def subdirM3DirectedEdge (u v : Fin 24) : Bool :=
  (u.val, v.val) ∈
    [ (0, 1), (1, 2), (2, 3), (3, 0),
      (4, 5), (5, 6), (6, 7), (7, 4),
      (8, 9), (9, 10), (10, 11), (11, 8),
      (12, 13), (13, 14), (14, 15), (15, 12),
      (16, 17), (17, 18), (18, 19), (19, 16),
      (20, 21), (21, 22), (22, 23), (23, 20),
      (0, 4), (1, 5), (2, 6), (3, 7),
      (0, 20), (1, 21), (2, 22), (3, 23),
      (12, 8), (13, 9), (14, 10), (15, 11),
      (4, 9), (5, 8), (6, 11), (7, 10),
      (20, 17), (21, 16), (22, 19), (23, 18),
      (12, 16), (13, 17), (14, 18), (15, 19) ]

/-- The `24`-vertex graph depicted in Figure 3 (`main.tex` lines 935–1034),
with vertices `0..23` corresponding to labels `1..24`. -/
def subdirM3FigGraph : SimpleGraph (Fin 24) where
  Adj u v := subdirM3DirectedEdge u v || subdirM3DirectedEdge v u
  symm.symm _ _ h := Bool.or_comm _ _ ▸ h
  loopless.irrefl := by decide

/-- Definitional expansion of adjacency in `subdirM3FigGraph`. -/
theorem subdirM3FigGraph_adj (u v : Fin 24) :
    subdirM3FigGraph.Adj u v ↔
      (subdirM3DirectedEdge u v || subdirM3DirectedEdge v u) = true :=
  Iff.rfl

instance instDecidableRelSubdirM3FigGraphAdj : DecidableRel subdirM3FigGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((subdirM3DirectedEdge u v || subdirM3DirectedEdge v u) = true))

/-- Projection `subdirM3FigProj : WeakHom subdirM3FigGraph (cycleGraph 6)` sending vertex `i` to
its square index `i / 4 : Fin 6`. -/
def subdirM3FigProj : WeakHom subdirM3FigGraph (cycleGraph 6) where
  toFun i := ⟨i.val / 4, by omega⟩
  map_adj_or_eq' {u v} h :=
    (by decide : ∀ a b : Fin 24, subdirM3FigGraph.Adj a b →
      (⟨a.val / 4, by omega⟩ : Fin 6) = ⟨b.val / 4, by omega⟩ ∨
      (cycleGraph 6).Adj ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩) u v h

@[simp, grind =]
theorem subdirM3FigProj_apply (i : Fin 24) :
    (subdirM3FigProj i).val = i.val / 4 :=
  rfl

/-- Explicit bundle isomorphism over `C₆` identifying
`subdirectGraph moebiusLadder62 moebiusLadder62Proj (C₆ □ K₂) (trivProj C₆ K₂)` with the
`24`-vertex graph `(subdirM3FigGraph, subdirM3FigProj)` of Figure 3. -/
def bundleIsoSubdirectMoebiusLadder62SubdirM3Fig :
    BundleIso
      (subdirectGraph moebiusLadder62 moebiusLadder62Proj
        (cycleGraph 6 □ completeGraph (Fin 2)) (trivProj (cycleGraph 6) (completeGraph (Fin 2))))
      (subdirectProj moebiusLadder62Proj (trivProj (cycleGraph 6) (completeGraph (Fin 2))))
      subdirM3FigGraph subdirM3FigProj :=
  let toF : {xy : (Fin 6 × Fin 2) × (Fin 6 × Fin 2) //
      moebiusLadder62Proj xy.1 = trivProj (cycleGraph 6) (completeGraph (Fin 2)) xy.2} →
      Fin 24 := fun u ↦
    let s : ℕ := if u.1.2.2 = 0 then u.1.1.2.val else 3 - u.1.1.2.val
    ⟨4 * u.1.1.1.val + s, by
      have hk : u.1.1.1.val < 6 := u.1.1.1.isLt
      have hb : u.1.1.2.val < 2 := u.1.1.2.isLt
      dsimp only [s]; split_ifs <;> omega⟩
  let invF : Fin 24 →
      {xy : (Fin 6 × Fin 2) × (Fin 6 × Fin 2) //
        moebiusLadder62Proj xy.1 = trivProj (cycleGraph 6) (completeGraph (Fin 2)) xy.2} :=
    fun i ↦
      let k : Fin 6 := ⟨i.val / 4, by omega⟩
      let s := i.val % 4
      have hs : s < 4 := Nat.mod_lt _ (by decide)
      let b₁ : Fin 2 := ⟨if s < 2 then s else 3 - s, by split_ifs <;> omega⟩
      let b₂ : Fin 2 := ⟨if s < 2 then 0 else 1, by split_ifs <;> omega⟩
      ⟨((k, b₁), (k, b₂)), rfl⟩
  have hleft : Function.LeftInverse invF toF := fun u ↦ by
    rcases u with ⟨⟨⟨k, b₁⟩, ⟨k', b₂⟩⟩, h⟩
    have hk : k = k' := h
    subst hk
    revert k b₁ b₂
    decide
  have hright : Function.RightInverse invF toF := by decide
  have hrel_inv : ∀ i j : Fin 24,
      (subdirectGraph moebiusLadder62 moebiusLadder62Proj
          (cycleGraph 6 □ completeGraph (Fin 2))
          (trivProj (cycleGraph 6) (completeGraph (Fin 2)))).Adj
        (invF i) (invF j) ↔ subdirM3FigGraph.Adj i j := by decide
  have hrel : ∀ u v : {xy : (Fin 6 × Fin 2) × (Fin 6 × Fin 2) //
        moebiusLadder62Proj xy.1 = trivProj (cycleGraph 6) (completeGraph (Fin 2)) xy.2},
      subdirM3FigGraph.Adj (toF u) (toF v) ↔
        (subdirectGraph moebiusLadder62 moebiusLadder62Proj
          (cycleGraph 6 □ completeGraph (Fin 2))
          (trivProj (cycleGraph 6) (completeGraph (Fin 2)))).Adj u v := fun u v ↦ by
    have h := (hrel_inv (toF u) (toF v)).symm
    rw [hleft u, hleft v] at h
    exact h
  { toIso := ⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩
    proj_comp := fun u ↦ Fin.ext <| by
      dsimp only [toF]
      change (4 * u.1.1.1.val +
        (if u.1.2.2 = 0 then u.1.1.2.val else 3 - u.1.1.2.val)) / 4 = u.1.1.1.val
      have hb : u.1.1.2.val < 2 := u.1.1.2.isLt
      split_ifs <;> omega }

/-- Bundle equivalence over `C₆` between `moebiusLadder62 ⊞ (C₆ □ K₂)` and
`(subdirM3FigGraph, subdirM3FigProj)`. -/
theorem bundleEquiv_subdirect_moebiusLadder62_subdirM3Fig :
    BundleEquiv
      (subdirectGraph moebiusLadder62 moebiusLadder62Proj
        (cycleGraph 6 □ completeGraph (Fin 2)) (trivProj (cycleGraph 6) (completeGraph (Fin 2))))
      (subdirectProj moebiusLadder62Proj (trivProj (cycleGraph 6) (completeGraph (Fin 2))))
      subdirM3FigGraph subdirM3FigProj :=
  bundleIsoSubdirectMoebiusLadder62SubdirM3Fig.toBundleEquiv

/-- `(subdirM3FigGraph, subdirM3FigProj, cycleGraph 6)` is a `(K₂ □ K₂)`-graph bundle over `C₆`.
-/
theorem isGraphBundle_subdirM3FigGraph :
    IsGraphBundle (completeGraph (Fin 2) □ completeGraph (Fin 2))
      subdirM3FigGraph (cycleGraph 6) subdirM3FigProj :=
  (isGraphBundle_subdirectGraph isGraphBundle_moebiusLadder62
    (isGraphBundle_trivProj (cycleGraph 6) (completeGraph (Fin 2)))).of_bundleEquiv
    bundleEquiv_subdirect_moebiusLadder62_subdirM3Fig.symm

private theorem bundleEquiv_subdirect_triv_cycle6 :
    BundleEquiv
      (subdirectGraph (cycleGraph 6 □ completeGraph (Fin 2))
        (trivProj (cycleGraph 6) (completeGraph (Fin 2)))
        (cycleGraph 6 □ completeGraph (Fin 2))
        (trivProj (cycleGraph 6) (completeGraph (Fin 2))))
      (subdirectProj (trivProj (cycleGraph 6) (completeGraph (Fin 2)))
        (trivProj (cycleGraph 6) (completeGraph (Fin 2))))
      (cycleGraph 6 □ (completeGraph (Fin 2) □ completeGraph (Fin 2)))
      (trivProj (cycleGraph 6) (completeGraph (Fin 2) □ completeGraph (Fin 2))) :=
  ⟨{ toFun := fun u ↦ (u.1.1.1, (u.1.1.2, u.1.2.2))
     invFun := fun x ↦ ⟨((x.1, x.2.1), (x.1, x.2.2)), rfl⟩
     left_inv := fun u ↦ Subtype.ext (Prod.ext rfl (Prod.ext u.2 rfl))
     right_inv := fun _ ↦ rfl
     map_rel_iff' := fun {a b} ↦ by
       rcases a with ⟨⟨⟨k₁, x₁⟩, ⟨k₁', x₂⟩⟩, ha⟩
       rcases b with ⟨⟨⟨k₂, y₁⟩, ⟨k₂', y₂⟩⟩, hb⟩
       have hk₁ : k₁ = k₁' := ha; have hk₂ : k₂ = k₂' := hb
       subst hk₁ hk₂
       revert k₁ k₂ x₁ x₂ y₁ y₂
       decide },
   fun _ ↦ rfl⟩

/-- Because `moebiusLadder62` is trivial over `C₆`, `(subdirM3FigGraph, subdirM3FigProj)` is a
trivial `(K₂ □ K₂)`-graph bundle over `C₆`. -/
theorem isTrivialBundle_subdirM3FigGraph :
    IsTrivialBundle (completeGraph (Fin 2) □ completeGraph (Fin 2))
      subdirM3FigGraph (cycleGraph 6) subdirM3FigProj :=
  (IsTrivialBundle.triv (cycleGraph 6)
      (completeGraph (Fin 2) □ completeGraph (Fin 2))).of_bundleEquiv
    (bundleEquiv_subdirect_moebiusLadder62_subdirM3Fig.symm.trans
      ((BundleEquiv.subdirectProd isTrivialBundle_moebiusLadder62
        (IsTrivialBundle.triv (cycleGraph 6) (completeGraph (Fin 2)))).trans
        bundleEquiv_subdirect_triv_cycle6))

/-- Formalization note witness for Example 4.3 (`main.tex` line 934): any `(K₂ □ K₂)`-graph
bundle over `C₃` has total vertex cardinality `12`, whereas Figure 3
(`subdirM3FigGraph`) has `24` vertices (`12 ≠ 24`). -/
theorem card_bundle_cycle3_k2_boxProd_k2_eq_twelve {V_X : Type*} [Fintype V_X]
    (X : SimpleGraph V_X) (p : WeakHom X (cycleGraph 3))
    (hB : IsGraphBundle (completeGraph (Fin 2) □ completeGraph (Fin 2)) X (cycleGraph 3) p) :
    Fintype.card V_X = 12 ∧ Fintype.card (Fin 24) = 24 ∧ (12 : ℕ) ≠ 24 := by
  classical
  have hfib : ∀ v : Fin 3, Fintype.card (p ⁻¹' {v}) = 4 := fun v ↦ by
    obtain ⟨e⟩ := hB.nonempty_fiberIso v
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fin]
  have hsplit : V_X ≃ Σ v : Fin 3, (p ⁻¹' {v}) :=
    { toFun := fun x ↦ ⟨p x, x, rfl⟩
      invFun := fun ⟨_, y, _⟩ ↦ y
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, y, hy⟩ ↦ by cases hy; rfl }
  refine ⟨?_, Fintype.card_fin 24, by decide⟩
  rw [Fintype.card_congr hsplit, Fintype.card_sigma]
  simp [hfib]

end SubdirM3Figure

end Papers.arxiv_2507_14530
