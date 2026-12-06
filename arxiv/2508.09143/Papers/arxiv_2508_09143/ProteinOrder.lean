module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09143.AngularIntervals
import Mathlib.Tactic

/-!
# Protein Chain Modeling and the Hand-Crafted (`hc`) Vertex Ordering

Formalization of Section 4 of `arXiv:2508.09143v3` (`2026_jogo.tex`):
* Section 4.1: `ResidueKind`, `ProteinAtom` (`5 * nRes + 2` atoms), `backbonePhi`, `backbonePsi`,
  `backboneOmega`, `proteinExactEdgeSet`, `proteinNOESYEdges`.
* Section 4.2 (Proposition 10 and clique table): `hcOrderEquiv`, `card_proteinAtom`,
  `strictTriangleInequalities_of_law_of_cosines`, `ncard_proteinExactEdgeSet` (`14 * nRes + 1`),
  `IsProteinIDGPInstance`, `hcOrder_s1_and_s2`, `hcOrder_isIDDGPOrder`,
  `four_mul_itbpResidueTreePaths`.
* Section 4.3: `vdwRadius`, `pdbDistWidth`, `adaptiveVdWScale`, `adaptiveVdWThreshold`,
  `pdbIntervalLo`, `pdbIntervalHi`, `distFromTorsion`.
-/

public section

namespace Papers.arxiv_2508_09143

variable {nRes : ℕ}

/-! ### Section 4.1: Residue Classes, Protein Chain Atoms, and Backbone Torsion Angles -/

/-- Amino acid residue category (Section 4.1): proline uses `H_{δ₂}`, glycine `H_{α₂}`. -/
inductive ResidueKind : Type | standard | proline | glycine deriving DecidableEq, Repr, Inhabited
/-- Role label `ϱ ∈ {N, δ₂}` for the nitrogen-associated hydrogen `H_ϱ^i` (Section 4.1). -/
inductive AmideHydrogenRole : Type | amideN | delta2 deriving DecidableEq, Repr, Inhabited
/-- Role label `ρ ∈ {α, α₂}` for the `C_α`-associated hydrogen `H_ρ^i` (Section 4.1). -/
inductive AlphaHydrogenRole : Type | alpha | alpha2 deriving DecidableEq, Repr, Inhabited

/-- Assignment of `ϱ ∈ {N, δ₂}` from `ResidueKind` (Section 4.1). -/
def ResidueKind.amideRole : ResidueKind → AmideHydrogenRole
  | .proline => .delta2 | .standard | .glycine => .amideN
/-- Assignment of `ρ ∈ {α, α₂}` from `ResidueKind` (Section 4.1). -/
def ResidueKind.alphaRole : ResidueKind → AlphaHydrogenRole
  | .glycine => .alpha2 | .standard | .proline => .alpha

@[simp] theorem ResidueKind.amideRole_proline : ResidueKind.proline.amideRole = .delta2 := by rfl
@[simp] theorem ResidueKind.alphaRole_glycine : ResidueKind.glycine.alphaRole = .alpha2 := by rfl

/-- Considered backbone and hydrogen atoms of an `nRes`-residue protein chain (Section 4.1):
N-terminal `H_3, H_2, H_N^1`, per-residue `N^{r+1}, C_α^{r+1}, H_ρ^{r+1}, C^{r+1}`, and
non-initial `H_ϱ^{r+1}` (`1 ≤ r.val`). -/
inductive ProteinAtom (nRes : ℕ) : Type
  | h3 | h2 | hN1
  | nAtom (r : Fin nRes) | cAlpha (r : Fin nRes)
  | hRho (r : Fin nRes) | cCarb (r : Fin nRes)
  | hVar (r : {r : Fin nRes // 1 ≤ r.val})
  deriving DecidableEq

instance : Fintype (ProteinAtom nRes) :=
  Fintype.ofEquiv (Fin 3 ⊕ (Fin 4 × Fin nRes) ⊕ {r : Fin nRes // 1 ≤ r.val})
    { toFun := fun
        | .inl 0 => .h3 | .inl 1 => .h2 | .inl 2 => .hN1
        | .inr (.inl (0, r)) => .nAtom r | .inr (.inl (1, r)) => .cAlpha r
        | .inr (.inl (2, r)) => .hRho r | .inr (.inl (3, r)) => .cCarb r
        | .inr (.inr r) => .hVar r
      invFun := fun
        | .h3 => .inl 0 | .h2 => .inl 1 | .hN1 => .inl 2
        | .nAtom r => .inr (.inl (0, r)) | .cAlpha r => .inr (.inl (1, r))
        | .hRho r => .inr (.inl (2, r)) | .cCarb r => .inr (.inl (3, r))
        | .hVar r => .inr (.inr r)
      left_inv := fun
        | .inl i => by fin_cases i <;> rfl
        | .inr (.inl (j, _)) => by fin_cases j <;> rfl
        | .inr (.inr _) => rfl
      right_inv := fun a ↦ by cases a <;> rfl }

/-! ### Section 4.2: Hand-Crafted (`hc`) Vertex Ordering -/

/-- Hand-crafted (`hc`) total vertex ordering bijection `Fin (5 * nRes + 2) ≃ ProteinAtom nRes`
for `1 ≤ nRes` (Section 4.2 of `2026_jogo.tex`). -/
def hcOrderEquiv (hn : 1 ≤ nRes) : Fin (5 * nRes + 2) ≃ ProteinAtom nRes where
  toFun := fun ⟨jv, hjv⟩ ↦
    match jv with
    | 0 => .h3 | 1 => .h2 | 2 => .hN1
    | 3 => .nAtom ⟨0, hn⟩ | 4 => .cAlpha ⟨0, hn⟩ | 5 => .hRho ⟨0, hn⟩ | 6 => .cCarb ⟨0, hn⟩
    | k + 7 =>
      let r : Fin nRes := ⟨k / 5 + 1, by omega⟩
      match k % 5 with
      | 0 => .hVar ⟨r, by dsimp [r]; omega⟩
      | 1 => .cAlpha r | 2 => .nAtom r | 3 => .hRho r | _ => .cCarb r
  invFun
    | .h3 => ⟨0, by omega⟩ | .h2 => ⟨1, by omega⟩ | .hN1 => ⟨2, by omega⟩
    | .nAtom ⟨0, _⟩ => ⟨3, by omega⟩ | .nAtom ⟨rv + 1, _⟩ => ⟨5 * rv + 9, by omega⟩
    | .cAlpha ⟨0, _⟩ => ⟨4, by omega⟩ | .cAlpha ⟨rv + 1, _⟩ => ⟨5 * rv + 8, by omega⟩
    | .hRho ⟨0, _⟩ => ⟨5, by omega⟩ | .hRho ⟨rv + 1, _⟩ => ⟨5 * rv + 10, by omega⟩
    | .cCarb ⟨0, _⟩ => ⟨6, by omega⟩ | .cCarb ⟨rv + 1, _⟩ => ⟨5 * rv + 11, by omega⟩
    | .hVar ⟨⟨0, _⟩, hr1⟩ => by simp at hr1
    | .hVar ⟨⟨rv + 1, _⟩, _⟩ => ⟨5 * rv + 7, by omega⟩
  left_inv := by
    rintro ⟨jv, hjv⟩
    match jv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | k + 7 =>
      set rem := k % 5 with hrem; have hremLt : rem < 5 := Nat.mod_lt _ (by decide)
      ext; dsimp only; rw [← hrem]; interval_cases rem <;> simp <;> omega
  right_inv a := by
    have h (rv c : ℕ) (_ : c < 5) : (5 * rv + c) / 5 = rv ∧ (5 * rv + c) % 5 = c :=
      ⟨by omega, by omega⟩
    cases a with
    | h3 | h2 | hN1 => rfl
    | nAtom r =>
      rcases r with ⟨_ | rv, _⟩; · rfl
      dsimp only [Nat.reduceAdd]; simp only [(h rv 2 (by decide)).1, (h rv 2 (by decide)).2]
    | cAlpha r =>
      rcases r with ⟨_ | rv, _⟩; · rfl
      dsimp only [Nat.reduceAdd]; simp only [(h rv 1 (by decide)).1, (h rv 1 (by decide)).2]
    | hRho r =>
      rcases r with ⟨_ | rv, _⟩; · rfl
      dsimp only [Nat.reduceAdd]; simp only [(h rv 3 (by decide)).1, (h rv 3 (by decide)).2]
    | cCarb r =>
      rcases r with ⟨_ | rv, _⟩; · rfl
      dsimp only [Nat.reduceAdd]; simp only [(h rv 4 (by decide)).1, (h rv 4 (by decide)).2]
    | hVar r =>
      rcases r with ⟨⟨_ | rv, _⟩, hr1⟩; · simp at hr1
      dsimp only [Nat.reduceAdd]
      simp only [show (5 * rv) / 5 = rv by omega, show (5 * rv) % 5 = 0 by omega]

@[simp] theorem hcOrderEquiv_zero (hn : 1 ≤ nRes) : hcOrderEquiv hn 0 = .h3 := by rfl
@[simp] theorem hcOrderEquiv_one (hn : 1 ≤ nRes) : hcOrderEquiv hn 1 = .h2 := by rfl
@[simp] theorem hcOrderEquiv_two (hn : 1 ≤ nRes) : hcOrderEquiv hn ⟨2, by omega⟩ = .hN1 := by rfl
@[simp] theorem hcOrderEquiv_symm_h3 (hn : 1 ≤ nRes) : ((hcOrderEquiv hn).symm .h3).1 = 0 := by rfl
@[simp] theorem hcOrderEquiv_symm_h2 (hn : 1 ≤ nRes) : ((hcOrderEquiv hn).symm .h2).1 = 1 := by rfl
@[simp] theorem hcOrderEquiv_symm_hN1 (hn : 1 ≤ nRes) :
    ((hcOrderEquiv hn).symm .hN1).val = 2 := by rfl
@[simp] theorem hcOrderEquiv_symm_nAtom (hn : 1 ≤ nRes) (r : Fin nRes) :
    ((hcOrderEquiv hn).symm (.nAtom r)).val = if r.val = 0 then 3 else 5 * r.val + 4 := by
  rcases r with ⟨_ | rv, _⟩ <;> simp [hcOrderEquiv]; omega
@[simp] theorem hcOrderEquiv_symm_cAlpha (hn : 1 ≤ nRes) (r : Fin nRes) :
    ((hcOrderEquiv hn).symm (.cAlpha r)).val = if r.val = 0 then 4 else 5 * r.val + 3 := by
  rcases r with ⟨_ | rv, _⟩ <;> simp [hcOrderEquiv]; omega
@[simp] theorem hcOrderEquiv_symm_hRho (hn : 1 ≤ nRes) (r : Fin nRes) :
    ((hcOrderEquiv hn).symm (.hRho r)).val = 5 * r.val + 5 := by
  rcases r with ⟨_ | rv, _⟩ <;> simp [hcOrderEquiv]; omega
@[simp] theorem hcOrderEquiv_symm_cCarb (hn : 1 ≤ nRes) (r : Fin nRes) :
    ((hcOrderEquiv hn).symm (.cCarb r)).val = 5 * r.val + 6 := by
  rcases r with ⟨_ | rv, _⟩ <;> simp [hcOrderEquiv]; omega
@[simp] theorem hcOrderEquiv_symm_hVar (hn : 1 ≤ nRes) (r : {r : Fin nRes // 1 ≤ r.val}) :
    ((hcOrderEquiv hn).symm (.hVar r)).val = 5 * r.1.val + 2 := by
  rcases r with ⟨⟨_ | rv, _⟩, hr1⟩; · simp at hr1
  simp [hcOrderEquiv]; omega

/-- Total number of modeled atoms in a protein chain of `nRes ≥ 1` residues is `5 * nRes + 2`
(Table 1, `2026_jogo.tex:1099-1126`). -/
theorem card_proteinAtom (hn : 1 ≤ nRes) : Fintype.card (ProteinAtom nRes) = 5 * nRes + 2 := by
  simpa using Fintype.card_congr (hcOrderEquiv hn).symm

/-- Benchmark instance vertex-count check: `|V| = 52` for `n_aa = 10` (Section 5). -/
theorem card_proteinAtom_ten : Fintype.card (ProteinAtom 10) = 52 := card_proteinAtom (by decide)

/-- Backbone torsion angle `φ_{r+1} := C^r - N^{r+1} - C_α^{r+1} - C^{r+1}` (Section 4.1). -/
noncomputable def backbonePhi (x : ProteinAtom nRes → EuclideanSpace ℝ (Fin 3))
    (r : Fin nRes) (hr : 1 ≤ r.val) : ℝ :=
  torsionAngle (x (.cCarb ⟨r.val - 1, by omega⟩)) (x (.nAtom r)) (x (.cAlpha r)) (x (.cCarb r))
/-- Backbone torsion angle `ψ_{r+1} := N^{r+1} - C_α^{r+1} - C^{r+1} - N^{r+2}` (Section 4.1). -/
noncomputable def backbonePsi (x : ProteinAtom nRes → EuclideanSpace ℝ (Fin 3))
    (r : Fin nRes) (hr : r.val + 1 < nRes) : ℝ :=
  torsionAngle (x (.nAtom r)) (x (.cAlpha r)) (x (.cCarb r)) (x (.nAtom ⟨r.val + 1, hr⟩))
/-- Peptide-bond torsion angle `ω_{r+1} := C_α^r - C^r - N^{r+1} - C_α^{r+1}` (Section 4.1). -/
noncomputable def backboneOmega (x : ProteinAtom nRes → EuclideanSpace ℝ (Fin 3))
    (r : Fin nRes) (hr : 1 ≤ r.val) : ℝ :=
  torsionAngle (x (.cAlpha ⟨r.val - 1, by omega⟩)) (x (.cCarb ⟨r.val - 1, by omega⟩))
    (x (.nAtom r)) (x (.cAlpha r))

theorem backbonePhi_mem_Ioc (x : ProteinAtom nRes → EuclideanSpace ℝ (Fin 3))
    (r : Fin nRes) (hr : 1 ≤ r.val) : backbonePhi x r hr ∈ Set.Ioc (-Real.pi) Real.pi :=
  torsionAngle_mem_Ioc _ _ _ _
theorem backbonePsi_mem_Ioc (x : ProteinAtom nRes → EuclideanSpace ℝ (Fin 3))
    (r : Fin nRes) (hr : r.val + 1 < nRes) : backbonePsi x r hr ∈ Set.Ioc (-Real.pi) Real.pi :=
  torsionAngle_mem_Ioc _ _ _ _
theorem backboneOmega_mem_Ioc (x : ProteinAtom nRes → EuclideanSpace ℝ (Fin 3))
    (r : Fin nRes) (hr : 1 ≤ r.val) : backboneOmega x r hr ∈ Set.Ioc (-Real.pi) Real.pi :=
  torsionAngle_mem_Ioc _ _ _ _

/-! ### Law-of-Cosines Strict Triangle Inequality Lemma (`2026_jogo.tex:999`) -/

/-- Positive side lengths `d₁, d₂` and `0 ≤ d₃` satisfying `d₃² = d₁² + d₂² - 2 d₁ d₂ cos θ` at
`θ ∈ (0, π)` satisfy `0 < d₃` and `StrictTriangleInequalities d₁ d₂ d₃` (`2026_jogo.tex:999`). -/
theorem strictTriangleInequalities_of_law_of_cosines {d₁ d₂ d₃ θ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 ≤ d₃) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hLaw : d₃ ^ 2 = d₁ ^ 2 + d₂ ^ 2 - 2 * d₁ * d₂ * Real.cos θ) :
    0 < d₃ ∧ StrictTriangleInequalities d₁ d₂ d₃ := by
  have hcosLt : Real.cos θ < 1 := by
    simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hcosGt : -1 < Real.cos θ := by
    simpa using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ.2
  have hSubSq : (d₁ - d₂) ^ 2 < d₃ ^ 2 := by
    have : 0 < 2 * d₁ * d₂ * (1 - Real.cos θ) := mul_pos (by positivity) (by linarith)
    nlinarith [sq_nonneg (d₁ - d₂)]
  have hAddSq : d₃ ^ 2 < (d₁ + d₂) ^ 2 := by
    have : 0 < 2 * d₁ * d₂ * (1 + Real.cos θ) := mul_pos (by positivity) (by linarith)
    nlinarith
  have hd₃Pos : 0 < d₃ := by
    by_contra hNotPos; have hd₃Zero : d₃ = 0 := le_antisymm (not_lt.mp hNotPos) hd₃
    subst hd₃Zero; nlinarith [sq_nonneg (d₁ - d₂)]
  have hAbsSub : |d₁ - d₂| < d₃ := by simpa [abs_of_pos hd₃Pos] using sq_lt_sq.mp hSubSq
  have hd₃Lt : d₃ < d₁ + d₂ := by
    simpa [abs_of_pos hd₃Pos, abs_of_pos (by positivity : 0 < d₁ + d₂)] using sq_lt_sq.mp hAddSq
  rw [abs_lt] at hAbsSub
  exact ⟨hd₃Pos, (strictTriangleInequalities_iff _ _ _).mpr ⟨by linarith, by linarith, hd₃Lt⟩⟩

/-! ### Protein Distance-Restraint Cliques, Exact Edge Count, and Proposition 10 -/

/-- All distinct unordered pairs within a vertex subset `S` (clique edges induced by `S`). -/
def cliqueEdgeSet {V : Type*} (S : Set V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ e = s(u, v)}

@[simp] theorem mem_cliqueEdgeSet_iff {V : Type*} (S : Set V) (u v : V) :
    s(u, v) ∈ cliqueEdgeSet S ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  refine ⟨fun ⟨a, ha, b, hb, hab, hEq⟩ ↦ ?_, fun ⟨hu, hv, huv⟩ ↦ ⟨u, hu, v, hv, huv, rfl⟩⟩
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb, hab⟩
  · exact ⟨hb, ha, hab.symm⟩

/-- Residue 1 N-terminal 5-clique `{H_3, H_2, H_N^1, N^1, C_α^1}` (Section 4.1). -/
def nTermCliqueAtoms (hn : 1 ≤ nRes) : Set (ProteinAtom nRes) :=
  {.h3, .h2, .hN1, .nAtom ⟨0, hn⟩, .cAlpha ⟨0, hn⟩}
/-- Intra-residue covalent/bond-angle 4-clique `{N^{r+1}, C_α^{r+1}, C^{r+1}, H_ρ^{r+1}}`. -/
def intraResidueCliqueAtoms (r : Fin nRes) : Set (ProteinAtom nRes) :=
  {.nAtom r, .cAlpha r, .cCarb r, .hRho r}
/-- Extended peptide-group 5-clique `{C_α^r, C^r, N^{r+1}, H_ϱ^{r+1}, C_α^{r+1}}`
(Assumptions 2 & 3, Section 4.1). -/
def peptideCliqueAtoms (r : Fin nRes) (hr : 1 ≤ r.val) : Set (ProteinAtom nRes) :=
  {.cAlpha ⟨r.val - 1, by omega⟩, .cCarb ⟨r.val - 1, by omega⟩, .nAtom r, .hVar ⟨r, hr⟩, .cAlpha r}

/-- Exact-distance edge set `E₀` of the modeled `nRes`-residue protein graph (Table 2). -/
def proteinExactEdgeSet (hn : 1 ≤ nRes) : Set (Sym2 (ProteinAtom nRes)) :=
  cliqueEdgeSet (nTermCliqueAtoms hn) ∪
    (⋃ r : Fin nRes, cliqueEdgeSet (intraResidueCliqueAtoms r)) ∪
    (⋃ r : {r : Fin nRes // 1 ≤ r.val}, cliqueEdgeSet (peptideCliqueAtoms r.1 r.2))

theorem not_isDiag_of_mem_proteinExactEdgeSet {hn : 1 ≤ nRes}
    {e : Sym2 (ProteinAtom nRes)} (he : e ∈ proteinExactEdgeSet hn) : ¬ e.IsDiag := by
  have hClique : ∀ {S : Set (ProteinAtom nRes)}, e ∈ cliqueEdgeSet S → ¬ e.IsDiag := by
    rintro S ⟨u, _, v, _, huv, rfl⟩; exact Sym2.mk_isDiag_iff.not.mpr huv
  rcases he with (he | he) | he
  · exact hClique he
  · rcases Set.mem_iUnion.mp he with ⟨_, hr⟩; exact hClique hr
  · rcases Set.mem_iUnion.mp he with ⟨_, hr⟩; exact hClique hr

/-- Residue index (`0 .. nRes - 1`) to which each `ProteinAtom` belongs (Section 4.1). -/
def ProteinAtom.residueIndex : ProteinAtom nRes → ℕ
  | .h3 | .h2 | .hN1 => 0
  | .nAtom r | .cAlpha r | .hRho r | .cCarb r => r.val
  | .hVar r => r.1.val

private def edgeMaxResidue (e : Sym2 (ProteinAtom nRes)) : ℕ :=
  Sym2.lift ⟨fun u v ↦ max u.residueIndex v.residueIndex, fun _ _ ↦ max_comm _ _⟩ e
private def initExactEdgeList (hn : 1 ≤ nRes) : List (Sym2 (ProteinAtom nRes)) :=
  let z : Fin nRes := ⟨0, hn⟩
  [s(.h3, .h2), s(.h3, .hN1), s(.h3, .nAtom z), s(.h3, .cAlpha z), s(.h2, .hN1),
   s(.h2, .nAtom z), s(.h2, .cAlpha z), s(.hN1, .nAtom z), s(.hN1, .cAlpha z),
   s(.nAtom z, .cAlpha z), s(.nAtom z, .cCarb z), s(.nAtom z, .hRho z),
   s(.cAlpha z, .cCarb z), s(.cAlpha z, .hRho z), s(.cCarb z, .hRho z)]
private def stepExactEdgeList (r : {r : Fin nRes // 1 ≤ r.val}) : List (Sym2 (ProteinAtom nRes)) :=
  let p : Fin nRes := ⟨r.1.val - 1, by omega⟩
  [s(.nAtom r.1, .cAlpha r.1), s(.nAtom r.1, .cCarb r.1), s(.nAtom r.1, .hRho r.1),
   s(.cAlpha r.1, .cCarb r.1), s(.cAlpha r.1, .hRho r.1), s(.cCarb r.1, .hRho r.1),
   s(.cAlpha p, .nAtom r.1), s(.cAlpha p, .hVar r), s(.cAlpha p, .cAlpha r.1),
   s(.cCarb p, .nAtom r.1), s(.cCarb p, .hVar r), s(.cCarb p, .cAlpha r.1),
   s(.nAtom r.1, .hVar r), s(.hVar r, .cAlpha r.1)]

private theorem card_initExactEdgeFinset (hn : 1 ≤ nRes) :
    (initExactEdgeList hn).toFinset.card = 15 := by
  let tag : ProteinAtom nRes → Fin 7 := fun
    | .h3 => 0 | .h2 => 1 | .hN1 => 2 | .nAtom _ => 3
    | .cAlpha _ => 4 | .hRho _ => 5 | .cCarb _ => 6 | .hVar _ => 0
  have hMap : (initExactEdgeList hn).map (Sym2.map tag) =
      ([s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(2, 4),
        s(3, 4), s(3, 6), s(3, 5), s(4, 6), s(4, 5), s(6, 5)] : List (Sym2 (Fin 7))) := rfl
  rw [List.toFinset_card_of_nodup (List.Nodup.of_map (Sym2.map tag) (hMap ▸ by decide))]; rfl

private theorem card_stepExactEdgeFinset (r : {r : Fin nRes // 1 ≤ r.val}) :
    (stepExactEdgeList r).toFinset.card = 14 := by
  let tag : ProteinAtom nRes → Fin 7 := fun
    | .cAlpha x => if x = r.1 then 3 else 0 | .cCarb x => if x = r.1 then 6 else 1
    | .hVar _ => 2 | .nAtom _ => 4 | .hRho _ => 5 | _ => 0
  have hrNe : (⟨r.1.val - 1, by omega⟩ : Fin nRes) ≠ r.1 := by
    intro h; have hval := congrArg Fin.val h; dsimp at hval; have := r.2; omega
  have hMap : (stepExactEdgeList r).map (Sym2.map tag) =
      ([s(4, 3), s(4, 6), s(4, 5), s(3, 6), s(3, 5), s(6, 5), s(0, 4), s(0, 2), s(0, 3),
        s(1, 4), s(1, 2), s(1, 3), s(4, 2), s(2, 3)] : List (Sym2 (Fin 7))) := by
    simp [stepExactEdgeList, tag, hrNe]
  rw [List.toFinset_card_of_nodup (List.Nodup.of_map (Sym2.map tag) (hMap ▸ by decide))]; rfl

private theorem coe_proteinExactEdgeFinset (hn : 1 ≤ nRes) :
    (((initExactEdgeList hn).toFinset ∪
        Finset.univ.biUnion fun r : {r : Fin nRes // 1 ≤ r.val} ↦
          (stepExactEdgeList r).toFinset : Finset (Sym2 (ProteinAtom nRes))) :
      Set (Sym2 (ProteinAtom nRes))) = proteinExactEdgeSet hn := by
  ext e
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset, proteinExactEdgeSet, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (he | ⟨r, he⟩)
    · simp only [initExactEdgeList, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (left; left; simp [nTermCliqueAtoms]; done)
        | (left; right; exact ⟨⟨0, hn⟩, by simp [intraResidueCliqueAtoms]⟩)
    · have hrValNe : r.1.val - 1 ≠ r.1.val := by have := r.2; omega
      simp only [stepExactEdgeList, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (left; right; refine ⟨r.1, ?_⟩; simp [intraResidueCliqueAtoms]; done)
        | (right; refine ⟨r, ?_⟩; simp [peptideCliqueAtoms, Fin.ext_iff, hrValNe])
  · rintro ((⟨u, hu, v, hv, huv, rfl⟩ | ⟨r, u, hu, v, hv, huv, rfl⟩) | ⟨r, u, hu, v, hv, huv, rfl⟩)
    · left; simp only [nTermCliqueAtoms, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact (huv rfl).elim | simp [initExactEdgeList, Sym2.eq_swap]
    · simp only [intraResidueCliqueAtoms, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases (if h0 : r.val = 0 then Or.inl (Fin.ext h0) else Or.inr (by omega) :
        r = ⟨0, hn⟩ ∨ 1 ≤ r.val) with rfl | hr1
      · left; rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first | exact (huv rfl).elim | simp [initExactEdgeList, Sym2.eq_swap]
      · right; refine ⟨⟨r, hr1⟩, ?_⟩
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first | exact (huv rfl).elim | simp [stepExactEdgeList, Sym2.eq_swap]
    · simp only [peptideCliqueAtoms, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact (huv rfl).elim
        | (right; refine ⟨r, ?_⟩; simp [stepExactEdgeList, Sym2.eq_swap]; done)
        | (by_cases hprev0 : r.1.val - 1 = 0
           · left; rw [show (⟨r.1.val - 1, by omega⟩ : Fin nRes) = ⟨0, hn⟩ from Fin.ext hprev0]
             simp [initExactEdgeList, Sym2.eq_swap]
           · right; refine ⟨⟨⟨r.1.val - 1, by omega⟩, by dsimp; omega⟩, ?_⟩
             simp [stepExactEdgeList, Sym2.eq_swap])

/-- Exact-distance edge count `|E₀| = 14 * nRes + 1` for `1 ≤ nRes` (Table 2). -/
theorem ncard_proteinExactEdgeSet (hn : 1 ≤ nRes) :
    (proteinExactEdgeSet hn).ncard = 14 * nRes + 1 := by
  have hInitMax : ∀ {e}, e ∈ (initExactEdgeList hn).toFinset → edgeMaxResidue e = 0 := by
    intro e he; rw [List.mem_toFinset] at he
    simp only [initExactEdgeList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hStepMax : ∀ {r : {r : Fin nRes // 1 ≤ r.val}} {e},
      e ∈ (stepExactEdgeList r).toFinset → edgeMaxResidue e = r.1.val := by
    intro r e he; have := r.2; rw [List.mem_toFinset] at he
    simp only [stepExactEdgeList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [edgeMaxResidue, Sym2.lift_mk, ProteinAtom.residueIndex, Nat.max_def] <;>
      split_ifs <;> omega
  rw [← coe_proteinExactEdgeFinset hn, Set.ncard_coe_finset]
  have hDisjInit : Disjoint (initExactEdgeList hn).toFinset
      (Finset.univ.biUnion fun r : {r : Fin nRes // 1 ≤ r.val} ↦
        (stepExactEdgeList r).toFinset) := by
    rw [Finset.disjoint_left]; intro e heInit heBi
    rcases Finset.mem_biUnion.mp heBi with ⟨r, _, heStep⟩
    have := hInitMax heInit; have := hStepMax heStep; have := r.2; omega
  let eSub : Fin (nRes - 1) ≃ {r : Fin nRes // 1 ≤ r.val} :=
    { toFun := fun k ↦ ⟨⟨k.val + 1, by omega⟩, by dsimp; omega⟩
      invFun := fun r ↦ ⟨r.1.val - 1, by have := r.2; omega⟩
      left_inv := fun k ↦ by ext; dsimp
      right_inv := fun r ↦ by ext; dsimp; have := r.2; omega }
  have hSubCard : Fintype.card {r : Fin nRes // 1 ≤ r.val} = nRes - 1 := by
    simpa using Fintype.card_congr eSub.symm
  rw [Finset.card_union_of_disjoint hDisjInit, card_initExactEdgeFinset hn,
    Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he₁ he₂
      exact hne (Subtype.ext (Fin.ext (by rw [← hStepMax he₁, hStepMax he₂]))))]
  simp only [Finset.sum_const, Finset.card_univ, hSubCard, card_stepExactEdgeFinset, smul_eq_mul]
  omega

/-- Benchmark exact-edge checks (Section 5): `141`, `211`, and `561` exact edges. -/
theorem ncard_proteinExactEdgeSet_benchmarks :
    (proteinExactEdgeSet (by decide : 1 ≤ 10)).ncard = 141 ∧
      (proteinExactEdgeSet (by decide : 1 ≤ 15)).ncard = 211 ∧
      (proteinExactEdgeSet (by decide : 1 ≤ 40)).ncard = 561 :=
  ⟨ncard_proteinExactEdgeSet (by decide), ncard_proteinExactEdgeSet (by decide),
   ncard_proteinExactEdgeSet (by decide)⟩
/-- Complete-graph interval-edge count `\binom{5 * nRes + 2}{2} - (14 * nRes + 1)` (Section 5). -/
def completeProteinIntervalEdgeCount (nRes : ℕ) : ℕ :=
  (5 * nRes + 2) * (5 * nRes + 1) / 2 - (14 * nRes + 1)
theorem completeProteinIntervalEdgeCount_benchmarks :
    completeProteinIntervalEdgeCount 10 = 1185 ∧ completeProteinIntervalEdgeCount 15 = 2715 ∧
      completeProteinIntervalEdgeCount 40 = 19740 := by decide
/-- Required NOESY inter-hydrogen interval edges from Assumption 4 (Section 4.1). -/
def proteinNOESYEdges (hn : 1 ≤ nRes) : Set (Sym2 (ProteinAtom nRes)) :=
  {s(.h2, .hRho ⟨0, hn⟩), s(.h3, .hRho ⟨0, hn⟩), s(.hN1, .hRho ⟨0, hn⟩)} ∪
    (⋃ r : {r : Fin nRes // 1 ≤ r.val},
      {s(.hRho ⟨r.1.val - 1, by omega⟩, .hVar r), s(.hVar r, .hRho r.1)})
/-- Backbone TALOS-N torsion-derived interval edges `{N^r, N^{r+1}}` and `{C^r, C^{r+1}}`. -/
def proteinTALOSEdges : Set (Sym2 (ProteinAtom nRes)) :=
  ⋃ r : {r : Fin nRes // 1 ≤ r.val},
    {s(.nAtom ⟨r.1.val - 1, by omega⟩, .nAtom r.1),
     s(.cCarb ⟨r.1.val - 1, by omega⟩, .cCarb r.1)}
theorem proteinNOESYEdges_nonempty (hn : 1 ≤ nRes) : (proteinNOESYEdges hn).Nonempty :=
  ⟨s(.h2, .hRho ⟨0, hn⟩), Or.inl (by simp)⟩
theorem not_isDiag_of_mem_proteinNOESYEdges {hn : 1 ≤ nRes}
    {e : Sym2 (ProteinAtom nRes)} (he : e ∈ proteinNOESYEdges hn) : ¬ e.IsDiag := by
  have h : ∀ {u v : ProteinAtom nRes}, u ≠ v → ¬ s(u, v).IsDiag :=
    fun huv ↦ Sym2.mk_isDiag_iff.not.mpr huv
  rcases he with (rfl | rfl | rfl) | he
  · exact h (by rintro ⟨⟩)
  · exact h (by rintro ⟨⟩)
  · exact h (by rintro ⟨⟩)
  · rcases Set.mem_iUnion.mp he with ⟨_, rfl | rfl⟩ <;> exact h (by rintro ⟨⟩)

/-- Required NOESY hydrogen interval edges are disjoint from `proteinExactEdgeSet`. -/
theorem disjoint_proteinExactEdgeSet_proteinNOESYEdges (hn : 1 ≤ nRes) :
    Disjoint (proteinExactEdgeSet hn) (proteinNOESYEdges hn) := by
  rw [Set.disjoint_right]; intro e heNOESY heExact
  have hNoRho : ∀ {u : ProteinAtom nRes} {r : Fin nRes},
      s(u, .hRho r) ∈ proteinExactEdgeSet hn → u = .nAtom r ∨ u = .cAlpha r ∨ u = .cCarb r := by
    rintro u r ((hN | hI) | hP)
    · rw [mem_cliqueEdgeSet_iff] at hN; simp [nTermCliqueAtoms] at hN
    · rcases Set.mem_iUnion.mp hI with ⟨r', hr'⟩
      rcases (mem_cliqueEdgeSet_iff _ _ _).mp hr' with ⟨hu, hrRho, huv⟩
      simp only [intraResidueCliqueAtoms, Set.mem_insert_iff, Set.mem_singleton_iff,
        ProteinAtom.hRho.injEq, reduceCtorEq, false_or] at hrRho; subst hrRho
      simp only [intraResidueCliqueAtoms, Set.mem_insert_iff, Set.mem_singleton_iff] at hu; tauto
    · rcases Set.mem_iUnion.mp hP with ⟨_, hr'⟩
      rw [mem_cliqueEdgeSet_iff] at hr'; simp [peptideCliqueAtoms] at hr'
  rcases heNOESY with (rfl | rfl | rfl) | heRest
  · rcases hNoRho heExact with h | h | h <;> cases h
  · rcases hNoRho heExact with h | h | h <;> cases h
  · rcases hNoRho heExact with h | h | h <;> cases h
  · rcases Set.mem_iUnion.mp heRest with ⟨_, rfl | rfl⟩
    · rw [Sym2.eq_swap] at heExact; rcases hNoRho heExact with h | h | h <;> cases h
    · rcases hNoRho heExact with h | h | h <;> cases h

/-- Predicate characterizing an `iDGP` instance `I` generated from an `nRes`-residue protein chain
under Assumptions 2, 3, and 4 (Sections 4.1–4.2 of `2026_jogo.tex`). -/
def IsProteinIDGPInstance (hn : 1 ≤ nRes) (I : IDGPInstance (ProteinAtom nRes)) : Prop :=
  I.exactEdges = proteinExactEdgeSet hn ∧ proteinNOESYEdges hn ⊆ I.graph.edgeSet ∧
    ∀ ⦃a b c⦄, s(a, b) ∈ proteinExactEdgeSet hn → s(b, c) ∈ proteinExactEdgeSet hn →
      s(a, c) ∈ proteinExactEdgeSet hn → ∃ θ ∈ Set.Ioo 0 Real.pi,
        I.exactDist a c ^ 2 = I.exactDist a b ^ 2 + I.exactDist b c ^ 2 -
          2 * I.exactDist a b * I.exactDist b c * Real.cos θ

@[simp] theorem isProteinIDGPInstance_iff (hn : 1 ≤ nRes) (I : IDGPInstance (ProteinAtom nRes)) :
    IsProteinIDGPInstance hn I ↔
      I.exactEdges = proteinExactEdgeSet hn ∧ proteinNOESYEdges hn ⊆ I.graph.edgeSet ∧
        ∀ ⦃a b c⦄, s(a, b) ∈ proteinExactEdgeSet hn → s(b, c) ∈ proteinExactEdgeSet hn →
          s(a, c) ∈ proteinExactEdgeSet hn → ∃ θ ∈ Set.Ioo 0 Real.pi,
            I.exactDist a c ^ 2 = I.exactDist a b ^ 2 + I.exactDist b c ^ 2 -
              2 * I.exactDist a b * I.exactDist b c * Real.cos θ := by rfl

private theorem isExactTriangleClique_of_proteinExact {hn : 1 ≤ nRes}
    {I : IDGPInstance (ProteinAtom nRes)} (hProt : IsProteinIDGPInstance hn I)
    {u v w : ProteinAtom nRes} (huv : s(u, v) ∈ proteinExactEdgeSet hn)
    (huw : s(u, w) ∈ proteinExactEdgeSet hn) (hvw : s(v, w) ∈ proteinExactEdgeSet hn) :
    I.IsExactTriangleClique u v w := by
  rcases hProt with ⟨hExEq, _, hCos⟩
  have huvE : s(u, v) ∈ I.exactEdges := hExEq.symm ▸ huv
  have huwE : s(u, w) ∈ I.exactEdges := hExEq.symm ▸ huw
  have hvwE : s(v, w) ∈ I.exactEdges := hExEq.symm ▸ hvw
  have hd₁ := I.exactDist_pos (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp huvE).1)
  have hd₂ := I.exactDist_pos (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp hvwE).1)
  have hd₃ := (I.exactDist_pos (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp huwE).1)).le
  rcases hCos huv hvw huw with ⟨θ, hθ, hLaw⟩
  have hTri := (strictTriangleInequalities_of_law_of_cosines hd₁ hd₂ hd₃ hθ hLaw).2
  rw [strictTriangleInequalities_iff] at hTri
  exact (I.isExactTriangleClique_iff u v w).mpr ⟨huvE, huwE, hvwE,
    (strictTriangleInequalities_iff _ _ _).mpr
      ⟨by linarith [hTri.1], by linarith [hTri.2.2], by linarith [hTri.2.1]⟩⟩
private theorem mem_proteinExact_of_nTerm {hn : 1 ≤ nRes} {u v : ProteinAtom nRes}
    (hu : u ∈ nTermCliqueAtoms hn) (hv : v ∈ nTermCliqueAtoms hn) (huv : u ≠ v) :
    s(u, v) ∈ proteinExactEdgeSet hn :=
  Or.inl (Or.inl ((mem_cliqueEdgeSet_iff _ _ _).mpr ⟨hu, hv, huv⟩))
private theorem mem_proteinExact_of_intra {hn : 1 ≤ nRes} (r : Fin nRes) {u v : ProteinAtom nRes}
    (hu : u ∈ intraResidueCliqueAtoms r) (hv : v ∈ intraResidueCliqueAtoms r) (huv : u ≠ v) :
    s(u, v) ∈ proteinExactEdgeSet hn :=
  Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, (mem_cliqueEdgeSet_iff _ _ _).mpr ⟨hu, hv, huv⟩⟩))
private theorem mem_proteinExact_of_peptide {hn : 1 ≤ nRes} (r : {r : Fin nRes // 1 ≤ r.val})
    {u v : ProteinAtom nRes} (hu : u ∈ peptideCliqueAtoms r.1 r.2)
    (hv : v ∈ peptideCliqueAtoms r.1 r.2) (huv : u ≠ v) : s(u, v) ∈ proteinExactEdgeSet hn :=
  Or.inr (Set.mem_iUnion.mpr ⟨r, (mem_cliqueEdgeSet_iff _ _ _).mpr ⟨hu, hv, huv⟩⟩)

/-- Verification of `S1` and `S2` across all 10 clique templates in the proof of Proposition 10
(Section 4.2 of `2026_jogo.tex`) for `hcOrderEquiv hn`. -/
theorem hcOrder_s1_and_s2 (hn : 1 ≤ nRes)
    {I : IDGPInstance (ProteinAtom nRes)} (hProt : IsProteinIDGPInstance hn I) :
    I.IsExactTriangleClique (hcOrderEquiv hn ⟨0, by omega⟩)
        (hcOrderEquiv hn ⟨1, by omega⟩) (hcOrderEquiv hn ⟨2, by omega⟩) ∧
      ∀ j : Fin (5 * nRes + 2), 3 ≤ j.val →
        ∃ i₁ i₂ i₃ : Fin (5 * nRes + 2),
          i₁ < j ∧ i₂ < j ∧ i₃ < j ∧
          hcOrderEquiv hn i₃ ∈ I.neighbors (hcOrderEquiv hn j) ∧
          s(hcOrderEquiv hn j, hcOrderEquiv hn i₂) ∈ I.exactEdges ∧
          s(hcOrderEquiv hn j, hcOrderEquiv hn i₁) ∈ I.exactEdges ∧
          I.IsExactTriangleClique (hcOrderEquiv hn i₃) (hcOrderEquiv hn i₂)
            (hcOrderEquiv hn i₁) := by
  have hEx : ∀ {a b}, s(a, b) ∈ proteinExactEdgeSet hn → s(a, b) ∈ I.exactEdges :=
    fun h ↦ hProt.1.symm ▸ h
  have hNbr : ∀ {a b}, s(a, b) ∈ proteinExactEdgeSet hn → a ∈ I.neighbors b := fun h ↦
    (I.mem_neighbors_iff _ _).mpr (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp (hEx h)).1)
  have hTriN : ∀ {a b c}, a ∈ nTermCliqueAtoms hn → b ∈ nTermCliqueAtoms hn →
      c ∈ nTermCliqueAtoms hn → a ≠ b → a ≠ c → b ≠ c → I.IsExactTriangleClique a b c :=
    fun ha hb hc hab hac hbc ↦ isExactTriangleClique_of_proteinExact hProt
      (mem_proteinExact_of_nTerm ha hb hab) (mem_proteinExact_of_nTerm ha hc hac)
      (mem_proteinExact_of_nTerm hb hc hbc)
  have hTriI : ∀ (r : Fin nRes) {a b c : ProteinAtom nRes},
      a ∈ intraResidueCliqueAtoms r → b ∈ intraResidueCliqueAtoms r →
      c ∈ intraResidueCliqueAtoms r → a ≠ b → a ≠ c → b ≠ c → I.IsExactTriangleClique a b c :=
    fun r {_ _ _} ha hb hc hab hac hbc ↦ isExactTriangleClique_of_proteinExact hProt
      (mem_proteinExact_of_intra r ha hb hab) (mem_proteinExact_of_intra r ha hc hac)
      (mem_proteinExact_of_intra r hb hc hbc)
  have hTriP : ∀ (r : {r : Fin nRes // 1 ≤ r.val}) {a b c : ProteinAtom nRes},
      a ∈ peptideCliqueAtoms r.1 r.2 → b ∈ peptideCliqueAtoms r.1 r.2 →
      c ∈ peptideCliqueAtoms r.1 r.2 → a ≠ b → a ≠ c → b ≠ c → I.IsExactTriangleClique a b c :=
    fun r {_ _ _} ha hb hc hab hac hbc ↦ isExactTriangleClique_of_proteinExact hProt
      (mem_proteinExact_of_peptide r ha hb hab) (mem_proteinExact_of_peptide r ha hc hac)
      (mem_proteinExact_of_peptide r hb hc hbc)
  have hnMem : ∀ k (hk : k < 5), hcOrderEquiv hn ⟨k, by omega⟩ ∈ nTermCliqueAtoms hn :=
    fun k hk ↦ by interval_cases k <;> dsimp [hcOrderEquiv, nTermCliqueAtoms] <;> tauto
  have hiN : ∀ r : Fin nRes, .nAtom r ∈ intraResidueCliqueAtoms r :=
    fun _ ↦ by simp [intraResidueCliqueAtoms]
  have hiA : ∀ r : Fin nRes, .cAlpha r ∈ intraResidueCliqueAtoms r :=
    fun _ ↦ by simp [intraResidueCliqueAtoms]
  have hiC : ∀ r : Fin nRes, .cCarb r ∈ intraResidueCliqueAtoms r :=
    fun _ ↦ by simp [intraResidueCliqueAtoms]
  have hiR : ∀ r : Fin nRes, .hRho r ∈ intraResidueCliqueAtoms r :=
    fun _ ↦ by simp [intraResidueCliqueAtoms]
  refine ⟨hTriN (hnMem 0 (by decide)) (hnMem 1 (by decide)) (hnMem 2 (by decide))
    (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩), ?_⟩
  rintro ⟨jv, hjv⟩ hj3; dsimp at hj3
  match jv with
  | 0 | 1 | 2 => omega
  | 3 =>
    exact ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩,
      Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide),
      hNbr (mem_proteinExact_of_nTerm (hnMem 0 (by decide)) (hnMem 3 (by decide)) (by rintro ⟨⟩)),
      hEx (mem_proteinExact_of_nTerm (hnMem 3 (by decide)) (hnMem 1 (by decide)) (by rintro ⟨⟩)),
      hEx (mem_proteinExact_of_nTerm (hnMem 3 (by decide)) (hnMem 2 (by decide)) (by rintro ⟨⟩)),
      hTriN (hnMem 0 (by decide)) (hnMem 1 (by decide)) (hnMem 2 (by decide))
        (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)⟩
  | 4 =>
    exact ⟨⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩,
      Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide),
      hNbr (mem_proteinExact_of_nTerm (hnMem 1 (by decide)) (hnMem 4 (by decide)) (by rintro ⟨⟩)),
      hEx (mem_proteinExact_of_nTerm (hnMem 4 (by decide)) (hnMem 2 (by decide)) (by rintro ⟨⟩)),
      hEx (mem_proteinExact_of_nTerm (hnMem 4 (by decide)) (hnMem 3 (by decide)) (by rintro ⟨⟩)),
      hTriN (hnMem 1 (by decide)) (hnMem 2 (by decide)) (hnMem 3 (by decide))
        (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)⟩
  | 5 =>
    exact ⟨⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩,
      Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide),
      (I.mem_neighbors_iff _ _).mpr
        (I.graph.mem_edgeSet.mp (hProt.2.1 (Or.inl (by simp [hcOrderEquiv])))),
      hEx (mem_proteinExact_of_intra ⟨0, hn⟩ (hiR _) (hiN _) (by rintro ⟨⟩)),
      hEx (mem_proteinExact_of_intra ⟨0, hn⟩ (hiR _) (hiA _) (by rintro ⟨⟩)),
      hTriN (hnMem 2 (by decide)) (hnMem 3 (by decide)) (hnMem 4 (by decide))
        (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)⟩
  | 6 =>
    exact ⟨⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩,
      Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide), Fin.mk_lt_mk.mpr (by decide),
      hNbr (mem_proteinExact_of_intra ⟨0, hn⟩ (hiN _) (hiC _) (by rintro ⟨⟩)),
      hEx (mem_proteinExact_of_intra ⟨0, hn⟩ (hiC _) (hiA _) (by rintro ⟨⟩)),
      hEx (mem_proteinExact_of_intra ⟨0, hn⟩ (hiC _) (hiR _) (by rintro ⟨⟩)),
      hTriI ⟨0, hn⟩ (hiN _) (hiA _) (hiR _) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)⟩
  | k + 7 =>
    let v := hcOrderEquiv hn
    let r : Fin nRes := ⟨k / 5 + 1, by omega⟩
    have hr1 : 1 ≤ r.val := by dsimp [r]; omega
    let rSub : {r : Fin nRes // 1 ≤ r.val} := ⟨r, hr1⟩
    let rPrev : Fin nRes := ⟨r.val - 1, by omega⟩
    have hrPrevNe : ProteinAtom.cAlpha rPrev ≠ ProteinAtom.cAlpha r := by
      intro h; injection h with h'; have := congrArg Fin.val h'; dsimp [rPrev, r] at this; omega
    have hpAP : .cAlpha rPrev ∈ peptideCliqueAtoms r hr1 := by simp [peptideCliqueAtoms, rPrev]
    have hpCP : .cCarb rPrev ∈ peptideCliqueAtoms r hr1 := by simp [peptideCliqueAtoms, rPrev]
    have hpN : .nAtom r ∈ peptideCliqueAtoms r hr1 := by simp [peptideCliqueAtoms]
    have hpHV : .hVar rSub ∈ peptideCliqueAtoms r hr1 := by simp [peptideCliqueAtoms, rSub]
    have hpA : .cAlpha r ∈ peptideCliqueAtoms r hr1 := by simp [peptideCliqueAtoms]
    have hIdxAP : (v.symm (.cAlpha rPrev)).val < k + 7 := by
      rw [hcOrderEquiv_symm_cAlpha]; split_ifs <;> [omega; (dsimp [rPrev, r]; omega)]
    have hIdxCP : (v.symm (.cCarb rPrev)).val < k + 7 := by
      rw [hcOrderEquiv_symm_cCarb]; dsimp [rPrev, r]; omega
    have hIdxRP : (v.symm (.hRho rPrev)).val < k + 7 := by
      rw [hcOrderEquiv_symm_hRho]; dsimp [rPrev, r]; omega
    have hSymmHV : (v.symm (.hVar rSub)).val = 5 * r.val + 2 := hcOrderEquiv_symm_hVar hn rSub
    have hSymmCA : (v.symm (.cAlpha r)).val = 5 * r.val + 3 := by
      rw [hcOrderEquiv_symm_cAlpha, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    have hSymmNA : (v.symm (.nAtom r)).val = 5 * r.val + 4 := by
      rw [hcOrderEquiv_symm_nAtom, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    have hSymmHR : (v.symm (.hRho r)).val = 5 * r.val + 5 := hcOrderEquiv_symm_hRho hn r
    have hSymmCC : (v.symm (.cCarb r)).val = 5 * r.val + 6 := hcOrderEquiv_symm_cCarb hn r
    have mkAt : ∀ {a : ProteinAtom nRes}, (v.symm a).val = k + 7 → v ⟨k + 7, hjv⟩ = a :=
      fun h ↦ (Equiv.eq_symm_apply _).mp (Fin.ext h.symm)
    have mkLt : ∀ {a : ProteinAtom nRes}, (v.symm a).val < k + 7 → v.symm a < ⟨k + 7, hjv⟩ :=
      fun h ↦ Fin.lt_def.mpr h
    set rem := k % 5
    have hremLt : rem < 5 := Nat.mod_lt _ (by decide)
    have hkDecomp : k + 7 = 5 * r.val + 2 + rem := by dsimp [r, rem]; omega
    interval_cases rem
    · have hvj : v ⟨k + 7, hjv⟩ = .hVar rSub := mkAt (by omega)
      refine ⟨v.symm (.cCarb rPrev), v.symm (.cAlpha rPrev), v.symm (.hRho rPrev),
        mkLt hIdxCP, mkLt hIdxAP, mkLt hIdxRP, ?_, ?_, ?_, ?_⟩ <;>
        simp only [v, Equiv.apply_symm_apply, hvj]
      · exact (I.mem_neighbors_iff _ _).mpr (I.graph.mem_edgeSet.mp
          (hProt.2.1 (Or.inr (Set.mem_iUnion.mpr ⟨rSub, by simp [rPrev, rSub]⟩))))
      · exact hEx (mem_proteinExact_of_peptide rSub hpHV hpAP (by rintro ⟨⟩))
      · exact hEx (mem_proteinExact_of_peptide rSub hpHV hpCP (by rintro ⟨⟩))
      · exact hTriI rPrev (hiR _) (hiA _) (hiC _) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    · have hvj : v ⟨k + 7, hjv⟩ = .cAlpha r := mkAt (by omega)
      refine ⟨v.symm (.hVar rSub), v.symm (.cCarb rPrev), v.symm (.cAlpha rPrev),
        mkLt (by omega), mkLt hIdxCP, mkLt hIdxAP, ?_, ?_, ?_, ?_⟩ <;>
        simp only [v, Equiv.apply_symm_apply, hvj]
      · exact hNbr (mem_proteinExact_of_peptide rSub hpAP hpA hrPrevNe)
      · exact hEx (mem_proteinExact_of_peptide rSub hpA hpCP (by rintro ⟨⟩))
      · exact hEx (mem_proteinExact_of_peptide rSub hpA hpHV (by rintro ⟨⟩))
      · exact hTriP rSub hpAP hpCP hpHV (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    · have hvj : v ⟨k + 7, hjv⟩ = .nAtom r := mkAt (by omega)
      refine ⟨v.symm (.cAlpha r), v.symm (.cCarb rPrev), v.symm (.cAlpha rPrev),
        mkLt (by omega), mkLt hIdxCP, mkLt hIdxAP, ?_, ?_, ?_, ?_⟩ <;>
        simp only [v, Equiv.apply_symm_apply, hvj]
      · exact hNbr (mem_proteinExact_of_peptide rSub hpAP hpN (by rintro ⟨⟩))
      · exact hEx (mem_proteinExact_of_peptide rSub hpN hpCP (by rintro ⟨⟩))
      · exact hEx (mem_proteinExact_of_peptide rSub hpN hpA (by rintro ⟨⟩))
      · exact hTriP rSub hpAP hpCP hpA (by rintro ⟨⟩) hrPrevNe (by rintro ⟨⟩)
    · have hvj : v ⟨k + 7, hjv⟩ = .hRho r := mkAt (by omega)
      refine ⟨v.symm (.cAlpha r), v.symm (.nAtom r), v.symm (.hVar rSub),
        mkLt (by omega), mkLt (by omega), mkLt (by omega), ?_, ?_, ?_, ?_⟩ <;>
        simp only [v, Equiv.apply_symm_apply, hvj]
      · exact (I.mem_neighbors_iff _ _).mpr (I.graph.mem_edgeSet.mp
          (hProt.2.1 (Or.inr (Set.mem_iUnion.mpr ⟨rSub, by simp [rSub]⟩))))
      · exact hEx (mem_proteinExact_of_intra r (hiR _) (hiN _) (by rintro ⟨⟩))
      · exact hEx (mem_proteinExact_of_intra r (hiR _) (hiA _) (by rintro ⟨⟩))
      · exact hTriP rSub hpHV hpN hpA (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    · have hvj : v ⟨k + 7, hjv⟩ = .cCarb r := mkAt (by omega)
      refine ⟨v.symm (.hRho r), v.symm (.cAlpha r), v.symm (.nAtom r),
        mkLt (by omega), mkLt (by omega), mkLt (by omega), ?_, ?_, ?_, ?_⟩ <;>
        simp only [v, Equiv.apply_symm_apply, hvj]
      · exact hNbr (mem_proteinExact_of_intra r (hiN _) (hiC _) (by rintro ⟨⟩))
      · exact hEx (mem_proteinExact_of_intra r (hiC _) (hiA _) (by rintro ⟨⟩))
      · exact hEx (mem_proteinExact_of_intra r (hiC _) (hiR _) (by rintro ⟨⟩))
      · exact hTriI r (hiN _) (hiA _) (hiR _) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)

/-- Proposition 10 (Section 4.2 of `2026_jogo.tex`): for any `nRes ≥ 1` protein chain instance
satisfying Assumptions 2, 3, and 4 (`IsProteinIDGPInstance`), `hcOrderEquiv hn` is an `iDDGP`
vertex ordering. -/
theorem hcOrder_isIDDGPOrder (hn : 1 ≤ nRes)
    {I : IDGPInstance (ProteinAtom nRes)} (hProt : IsProteinIDGPInstance hn I) :
    I.IsIDDGPOrder (hcOrderEquiv hn) :=
  (I.isIDDGPOrder_iff (hcOrderEquiv hn)).mpr ⟨by omega, hcOrder_s1_and_s2 hn hProt⟩

/-! ### Search-Tree Path Reduction & Section 4.3 PDB Instance Interval Bounds -/

/-- Per-residue search-tree path count in `iBP` / `iABP` (Figure 7, `2026_jogo.tex:1008-1013`). -/
def iabpResidueTreePaths (nSamples : ℕ) : ℕ := (2 * nSamples) * 2 * 1 * (2 * nSamples) * 2
/-- Per-residue search-tree path count in `iTBP` (Figure 8, `2026_jogo.tex:1016-1021`). -/
def itbpResidueTreePaths (nSamples : ℕ) : ℕ := (2 * nSamples) * 1 * 1 * (2 * nSamples) * 1

/-- Chirality and peptide planarity reduce per-residue paths to `1/4` (Section 4.2). -/
theorem four_mul_itbpResidueTreePaths (nSamples : ℕ) :
    4 * itbpResidueTreePaths nSamples = iabpResidueTreePaths nSamples := by
  dsimp [itbpResidueTreePaths, iabpResidueTreePaths]; ring
theorem itbpResidueTreePaths_cast_eq_quarter (nSamples : ℕ) :
    (itbpResidueTreePaths nSamples : ℝ) = (1 / 4 : ℝ) * (iabpResidueTreePaths nSamples : ℝ) := by
  have h : (4 : ℝ) * (itbpResidueTreePaths nSamples : ℝ) = (iabpResidueTreePaths nSamples : ℝ) := by
    exact_mod_cast four_mul_itbpResidueTreePaths nSamples
  linarith
theorem chain_itbpResidueTreePaths_reduction (k nSamples : ℕ) :
    4 ^ k * (itbpResidueTreePaths nSamples) ^ k = (iabpResidueTreePaths nSamples) ^ k := by
  rw [← mul_pow, four_mul_itbpResidueTreePaths]

/-- Chemical element of a modeled protein atom (Section 4.3). -/
inductive AtomElement : Type | nitrogen | carbon | hydrogen deriving DecidableEq, Repr, Inhabited
/-- Chemical element of each `ProteinAtom` (`N`, `C`, or `H`). -/
def ProteinAtom.element : ProteinAtom nRes → AtomElement
  | .h3 | .h2 | .hN1 | .hRho _ | .hVar _ => .hydrogen
  | .nAtom _ => .nitrogen | .cAlpha _ | .cCarb _ => .carbon
/-- Bondi van der Waals radii (in Å) adopted in Section 4.3. -/
noncomputable def vdwRadius : AtomElement → ℝ
  | .nitrogen => 31 / 20 | .carbon => 17 / 10 | .hydrogen => 6 / 5
theorem vdwRadius_pos (el : AtomElement) : 0 < vdwRadius el := by cases el <;> norm_num [vdwRadius]
/-- Natural van der Waals distance threshold `vdWr(u) + vdWr(v)` (Section 4.3). -/
noncomputable def naturalVdWThreshold (u v : ProteinAtom nRes) : ℝ :=
  vdwRadius u.element + vdwRadius v.element
/-- Interval width `ε_{d_{i,j}}` parameterized by `(epsShort, epsLong)` (Section 4.3):
`epsShort` when `u` and `v` belong to the same or adjacent residues, and `epsLong` otherwise. -/
def pdbDistWidth (epsShort epsLong : ℝ) (u v : ProteinAtom nRes) : ℝ :=
  if u.residueIndex ≤ v.residueIndex + 1 ∧ v.residueIndex ≤ u.residueIndex + 1 then
    epsShort
  else epsLong
theorem pdbDistWidth_pos {epsShort epsLong : ℝ} (hs : 0 < epsShort) (hl : 0 < epsLong)
    (u v : ProteinAtom nRes) : 0 < pdbDistWidth epsShort epsLong u v := by
  unfold pdbDistWidth; split_ifs <;> assumption
/-- Admissible tenths `m ∈ {1, ..., 10}` with `(m / 10) * vdW₀ < d` (Section 4.3). -/
noncomputable def adaptiveVdWTenths (vdW₀ d : ℝ) : Finset ℕ := by
  classical exact (Finset.Icc 1 10).filter fun m ↦ ((m : ℝ) / 10) * vdW₀ < d
/-- Adaptive van der Waals scaling factor `α = max {k ∈ {0.1, ..., 1.0} | k * vdW₀ < d}`. -/
noncomputable def adaptiveVdWScale (vdW₀ d : ℝ) : ℝ :=
  if h : (adaptiveVdWTenths vdW₀ d).Nonempty then
    (((adaptiveVdWTenths vdW₀ d).max' h : ℕ) : ℝ) / 10
  else 0
/-- Relaxed van der Waals lower threshold `vdWt = α * vdW₀` (Section 4.3). -/
noncomputable def adaptiveVdWThreshold (vdW₀ d : ℝ) : ℝ := adaptiveVdWScale vdW₀ d * vdW₀

theorem adaptiveVdWThreshold_pos_and_lt {vdW₀ d : ℝ} (hvdW : 0 < vdW₀) (hd : vdW₀ / 10 < d) :
    0 < adaptiveVdWThreshold vdW₀ d ∧ adaptiveVdWThreshold vdW₀ d < d := by
  classical
  unfold adaptiveVdWThreshold adaptiveVdWScale
  have h1Mem : (1 : ℕ) ∈ adaptiveVdWTenths vdW₀ d := by
    unfold adaptiveVdWTenths
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by linarith⟩
  have hNE : (adaptiveVdWTenths vdW₀ d).Nonempty := ⟨1, h1Mem⟩
  simp only [hNE, ↓reduceDIte]
  set M : ℕ := (adaptiveVdWTenths vdW₀ d).max' hNE
  have hMMem : M ∈ adaptiveVdWTenths vdW₀ d := Finset.max'_mem _ hNE
  have hPosM : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.le_max' _ 1 h1Mem)
  exact ⟨by positivity, by unfold adaptiveVdWTenths at hMMem; exact (Finset.mem_filter.mp hMMem).2⟩

/-- Lower PDB interval bound `max(d* - ε / 2, vdWt)` (Section 4.3). -/
noncomputable def pdbIntervalLo (dStar eps vdwThresh : ℝ) : ℝ := max (dStar - eps / 2) vdwThresh
/-- Upper PDB interval bound `min(d* + ε / 2, 5)` (Section 4.3). -/
noncomputable def pdbIntervalHi (dStar eps : ℝ) : ℝ := min (dStar + eps / 2) 5
/-- Generated PDB torsion interval `[τ* - ε_τ / 2, τ* + ε_τ / 2]` (Section 4.3). -/
noncomputable def pdbTorsionInterval (tauStar epsTau : ℝ) : Set ℝ :=
  Set.Icc (tauStar - epsTau / 2) (tauStar + epsTau / 2)

theorem pdbIntervalLo_pos {dStar eps vdwThresh : ℝ} (hvdw : 0 < vdwThresh) :
    0 < pdbIntervalLo dStar eps vdwThresh := lt_of_lt_of_le hvdw (le_max_right _ _)
theorem pdbIntervalLo_le_pdbIntervalHi {dStar eps vdwThresh : ℝ}
    (heps : 0 ≤ eps) (hvdw : vdwThresh ≤ dStar + eps / 2) (hvdw5 : vdwThresh ≤ 5)
    (hd5 : dStar - eps / 2 ≤ 5) :
    pdbIntervalLo dStar eps vdwThresh ≤ pdbIntervalHi dStar eps :=
  max_le (le_min (by linarith) hd5) (le_min hvdw hvdw5)
theorem pdbInterval_width_unclamped {dStar eps vdwThresh : ℝ}
    (hLo : vdwThresh ≤ dStar - eps / 2) (hHi : dStar + eps / 2 ≤ 5) :
    pdbIntervalHi dStar eps - pdbIntervalLo dStar eps vdwThresh = eps := by
  unfold pdbIntervalLo pdbIntervalHi; rw [max_eq_left hLo, min_eq_left hHi]; ring

/-- Instantiation of `adaptiveVdWThreshold_pos_and_lt` on two modeled protein atoms `u, v` and
realization coordinates `x`. -/
theorem adaptiveVdWThreshold_atom_pair {u v : ProteinAtom nRes}
    {x : ProteinAtom nRes → EuclideanSpace ℝ (Fin 3)}
    (hd : naturalVdWThreshold u v / 10 < ‖x u - x v‖) :
    0 < adaptiveVdWThreshold (naturalVdWThreshold u v) ‖x u - x v‖ ∧
      adaptiveVdWThreshold (naturalVdWThreshold u v) ‖x u - x v‖ < ‖x u - x v‖ :=
  adaptiveVdWThreshold_pos_and_lt
    (add_pos (vdwRadius_pos u.element) (vdwRadius_pos v.element)) hd

/-- Distance induced by a torsion angle `τ` via rearranging the torsion cosine equation:
`d(τ) = √(p - 2 q cos τ)` (Section 4.3). -/
noncomputable def distFromTorsion (p q τ : ℝ) : ℝ :=
  Real.sqrt (p - 2 * q * Real.cos τ)

theorem distFromTorsion_def (p q τ : ℝ) :
    distFromTorsion p q τ = Real.sqrt (p - 2 * q * Real.cos τ) := by rfl

theorem distFromTorsion_sq {p q : ℝ} (hpq : 2 * q ≤ p) (hq : 0 ≤ 2 * q) (τ : ℝ) :
    distFromTorsion p q τ ^ 2 = p - 2 * q * Real.cos τ := by
  rw [distFromTorsion_def, Real.sq_sqrt (by nlinarith [Real.cos_le_one τ])]

theorem distFromTorsion_mem_Icc_sqrt {p q : ℝ} (hq : 0 ≤ 2 * q) (τ : ℝ) :
    distFromTorsion p q τ ∈ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)) := by
  rw [distFromTorsion_def, Set.mem_Icc]
  exact ⟨Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one τ]),
    Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_cos τ])⟩

theorem tauPlus_distFromTorsion {p q τ : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p)
    (hτ : τ ∈ Set.Icc 0 Real.pi) : tauPlus p q (distFromTorsion p q τ) = τ := by
  rw [tauPlus_def, distFromTorsion_sq hpq hq.le τ,
    show (p - (p - 2 * q * Real.cos τ)) / (2 * q) = Real.cos τ by
      rw [div_eq_iff hq.ne']; ring,
    Real.arccos_cos hτ.1 hτ.2]

/-- Image of a non-negative torsion interval `[tauLo, tauHi] ⊆ [0, π]` under `distFromTorsion p q`
is the distance interval `[distFromTorsion p q tauLo, distFromTorsion p q tauHi]`
(Section 4.3). -/
theorem distFromTorsion_image_Icc_nonneg {p q tauLo tauHi : ℝ}
    (hq : 0 < 2 * q) (hpq : 2 * q ≤ p) (hLoHi : tauLo ≤ tauHi)
    (hSub : Set.Icc tauLo tauHi ⊆ Set.Icc 0 Real.pi) :
    distFromTorsion p q '' Set.Icc tauLo tauHi =
      Set.Icc (distFromTorsion p q tauLo) (distFromTorsion p q tauHi) := by
  have hmono : MonotoneOn (distFromTorsion p q) (Set.Icc 0 Real.pi) := by
    intro a ha b hb hab
    rw [distFromTorsion_def, distFromTorsion_def]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.strictAntiOn_cos.antitoneOn ha hb hab])
  ext d; constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨hmono (hSub ⟨le_rfl, hLoHi⟩) (hSub hτ) hτ.1,
      hmono (hSub hτ) (hSub ⟨hLoHi, le_rfl⟩) hτ.2⟩
  · rintro ⟨hdLo, hdHi⟩
    have hLoMem := hSub ⟨le_rfl, hLoHi⟩
    have hHiMem := hSub ⟨hLoHi, le_rfl⟩
    have hsubRng : d ∈ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)) :=
      ⟨le_trans (distFromTorsion_mem_Icc_sqrt hq.le tauLo).1 hdLo,
       le_trans hdHi (distFromTorsion_mem_Icc_sqrt hq.le tauHi).2⟩
    have hd0 : 0 ≤ d := le_trans (Real.sqrt_nonneg _) hsubRng.1
    refine ⟨tauPlus p q d, ⟨?_, ?_⟩, ?_⟩
    · rw [← tauPlus_distFromTorsion hq hpq hLoMem]
      exact (strictMonoOn_tauPlus hq hpq).monotoneOn
        (distFromTorsion_mem_Icc_sqrt hq.le tauLo) hsubRng hdLo
    · rw [← tauPlus_distFromTorsion hq hpq hHiMem]
      exact (strictMonoOn_tauPlus hq hpq).monotoneOn hsubRng
        (distFromTorsion_mem_Icc_sqrt hq.le tauHi) hdHi
    · rw [distFromTorsion_def, tauPlus_def]
      have hc : (p - d ^ 2) / (2 * q) ∈ Set.Icc (-1 : ℝ) 1 := by
        have h1 : p - 2 * q ≤ d ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsubRng.1 2
          rwa [Real.sq_sqrt (by linarith)] at this
        have h2 : d ^ 2 ≤ p + 2 * q := by
          have := pow_le_pow_left₀ hd0 hsubRng.2 2
          rwa [Real.sq_sqrt (by linarith)] at this
        exact ⟨by rw [le_div_iff₀ hq]; linarith, by rw [div_le_iff₀ hq]; linarith⟩
      rw [Real.cos_arccos hc.1 hc.2,
        show p - 2 * q * ((p - d ^ 2) / (2 * q)) = d ^ 2 by
          rw [mul_div_cancel₀ _ hq.ne']; ring,
        Real.sqrt_sq hd0]

end Papers.arxiv_2508_09143
