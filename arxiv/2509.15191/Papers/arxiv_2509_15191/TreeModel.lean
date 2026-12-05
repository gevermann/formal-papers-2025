module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.TreeSet
public import Papers.arxiv_2509_15191.TreeModelCriterion

/-!
# Construction of the Tree Model $\mathcal{M} \models \mathsf{Q} + \Theta$

This module equips $M = \mathbb{N} \sqcup \mathbb{T}$ with the `robinsonLang`-structure
$\mathcal{M}$ using $\mathrm{S}^{\mathcal{M}}$, $\mathrm{P}^{\mathcal{M}}$, $+^{\mathcal{M}}$, and
$\times^{\mathcal{M}}$, proves the three operational lemmas (`cantor_robinson.tex`,
lines 1353–1357, 1461–1480, 1582–1590), and concludes $\mathcal{M} \models \mathsf{Q} + \Theta$
(`cantor_robinson.tex`, lines 1662–1664) for Juvenal Murwanashyaka, *"A non-sequential arithmetical
theory with pairing"* (`arXiv:2509.15191v1`).

## Main declarations

* **Carrier `MModel` and `robinsonLang`-structure**: `MModel`, `mSucc`, `mPred`, `mAdd`, `mMul`,
  `instStructureMModel`, `natEmbed_mModel`, `mem_stdPart_mModel_iff`, and
  `notMem_stdPart_mModel_iff`.
* **Operational lemmas**: `mSucc_injective`, `mSucc_ne_zero`, `mSucc_mPred`,
  `eq_zero_or_exists_mSucc`, `mAdd_nonstd_injective`, `mAdd_nonstd_acyclic`, `mAdd_nat_comm`,
  `mAdd_zero`, `mAdd_mSucc`, `mMul_zero`, and `mMul_mSucc`.
* **Model verification & non-commutativity**: `instModelQTheoryMModel`,
  `instModelQThetaTheoryMModel`, and `mModel_add_noncomm`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Carrier `MModel` and `robinsonLang`-structure $\mathcal{M}$ -/

/-- Universe $M = \mathbb{N} \sqcup \mathbb{T}$ of the non-standard model $\mathcal{M}$
(`cantor_robinson.tex`, line 1329). -/
abbrev MModel : Type := ℕ ⊕ ↥TSet

/-- Successor operation $\mathrm{S}^{\mathcal{M}}$ on `MModel`. -/
noncomputable def mSucc : MModel → MModel
  | Sum.inl n => Sum.inl (n + 1)
  | Sum.inr g => Sum.inr (tSucc g)

/-- Predecessor operation $\mathrm{P}^{\mathcal{M}}$ on `MModel`. -/
noncomputable def mPred : MModel → MModel
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl (n + 1) => Sum.inl n
  | Sum.inr g => Sum.inr (tPred g)

/-- Addition operation $+^{\mathcal{M}}$ on `MModel` (`cantor_robinson.tex`,
lines 1438–1451). -/
noncomputable def mAdd : MModel → MModel → MModel
  | Sum.inl m, Sum.inl n => Sum.inl (m + n)
  | Sum.inr g, Sum.inr h => Sum.inr ⟨bPair g.1 h.1, bPair_mem_TSet g.2 h.2⟩
  | Sum.inl m, Sum.inr g => Sum.inr (tSucc^[m] g)
  | Sum.inr g, Sum.inl m => Sum.inr (tSucc^[m] g)

/-- Multiplication operation $\times^{\mathcal{M}}$ on `MModel` (`cantor_robinson.tex`,
lines 1554–1567). -/
noncomputable def mMul : MModel → MModel → MModel
  | Sum.inl m, Sum.inl n => Sum.inl (m * n)
  | Sum.inl m, Sum.inr g => Sum.inr ⟨dConst 0 (m * tChi g), dConst_mem_TSet 0 _⟩
  | Sum.inr _, Sum.inl 0 => Sum.inl 0
  | Sum.inr g, Sum.inl (n + 1) => Sum.inr ⟨aMap (n + 1) g.1, aMap_mem_TSet (n + 1) g.2⟩
  | Sum.inr g, Sum.inr h => Sum.inr ⟨rMap (tChi h) g.1, rMap_mem_TSet (tChi h) g.2⟩

/-- Equip `MModel` with its `robinsonLang`-structure. -/
noncomputable instance instStructureMModel : robinsonLang.Structure MModel :=
  mkRobinsonStructure (Sum.inl 0) mSucc mAdd mMul

@[simp]
theorem mSucc_inl (n : ℕ) : mSucc (Sum.inl n) = Sum.inl (n + 1) := by rw [mSucc]

@[simp]
theorem mSucc_inr (g : ↥TSet) : mSucc (Sum.inr g) = Sum.inr (tSucc g) := by rw [mSucc]

@[simp]
theorem mPred_inl_zero : mPred (Sum.inl 0) = Sum.inl 0 := by rw [mPred]

@[simp]
theorem mPred_inl_succ (n : ℕ) : mPred (Sum.inl (n + 1)) = Sum.inl n := by rw [mPred]

@[simp]
theorem mPred_inr (g : ↥TSet) : mPred (Sum.inr g) = Sum.inr (tPred g) := by rw [mPred]

@[simp]
theorem mAdd_inl_inl (m n : ℕ) : mAdd (Sum.inl m) (Sum.inl n) = Sum.inl (m + n) := by rw [mAdd]

@[simp]
theorem mAdd_inr_inr (g h : ↥TSet) :
    mAdd (Sum.inr g) (Sum.inr h) = Sum.inr ⟨bPair g.1 h.1, bPair_mem_TSet g.2 h.2⟩ := by
  rw [mAdd]

@[simp]
theorem mAdd_inl_inr (m : ℕ) (g : ↥TSet) :
    mAdd (Sum.inl m) (Sum.inr g) = Sum.inr (tSucc^[m] g) := by rw [mAdd]

@[simp]
theorem mAdd_inr_inl (g : ↥TSet) (m : ℕ) :
    mAdd (Sum.inr g) (Sum.inl m) = Sum.inr (tSucc^[m] g) := by rw [mAdd]

@[simp]
theorem mMul_inl_inl (m n : ℕ) : mMul (Sum.inl m) (Sum.inl n) = Sum.inl (m * n) := by rw [mMul]

@[simp]
theorem mMul_inl_inr (m : ℕ) (g : ↥TSet) :
    mMul (Sum.inl m) (Sum.inr g) = Sum.inr ⟨dConst 0 (m * tChi g), dConst_mem_TSet 0 _⟩ := by
  rw [mMul]

@[simp]
theorem mMul_inr_zero (g : ↥TSet) : mMul (Sum.inr g) (Sum.inl 0) = Sum.inl 0 := by rw [mMul]

@[simp]
theorem mMul_inr_succ (g : ↥TSet) (n : ℕ) :
    mMul (Sum.inr g) (Sum.inl (n + 1)) =
      Sum.inr ⟨aMap (n + 1) g.1, aMap_mem_TSet (n + 1) g.2⟩ := by rw [mMul]

@[simp]
theorem mMul_inr_inr (g h : ↥TSet) :
    mMul (Sum.inr g) (Sum.inr h) =
      Sum.inr ⟨rMap (tChi h) g.1, rMap_mem_TSet (tChi h) g.2⟩ := by rw [mMul]

theorem qZero_mModel : qZero MModel = Sum.inl 0 := by
  change @qZero MModel (mkRobinsonStructure (Sum.inl 0) mSucc mAdd mMul) = Sum.inl 0
  exact qZero_mkRobinsonStructure _ _ _ _

theorem qSucc_mModel (x : MModel) : qSucc MModel x = mSucc x := by
  change @qSucc MModel (mkRobinsonStructure (Sum.inl 0) mSucc mAdd mMul) x = mSucc x
  exact qSucc_mkRobinsonStructure _ _ _ _ x

theorem qAdd_mModel (x y : MModel) : qAdd MModel x y = mAdd x y := by
  change @qAdd MModel (mkRobinsonStructure (Sum.inl 0) mSucc mAdd mMul) x y = mAdd x y
  exact qAdd_mkRobinsonStructure _ _ _ _ x y

theorem qMul_mModel (x y : MModel) : qMul MModel x y = mMul x y := by
  change @qMul MModel (mkRobinsonStructure (Sum.inl 0) mSucc mAdd mMul) x y = mMul x y
  exact qMul_mkRobinsonStructure _ _ _ _ x y

@[simp]
theorem natEmbed_mModel (n : ℕ) : natEmbed MModel n = Sum.inl n := by
  induction n with
  | zero => rw [natEmbed_zero, qZero_mModel]
  | succ n ih => simp [natEmbed_succ, ih]

@[simp]
theorem mem_stdPart_mModel_iff {x : MModel} : x ∈ stdPart MModel ↔ ∃ n : ℕ, x = Sum.inl n := by
  simp only [mem_stdPart_iff, natEmbed_mModel]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

theorem notMem_stdPart_mModel_iff {x : MModel} :
    x ∉ stdPart MModel ↔ ∃ g : ↥TSet, x = Sum.inr g := by
  cases x <;> simp

theorem sum_inr_notMem_stdPart_mModel (g : ↥TSet) :
    (Sum.inr g : MModel) ∉ stdPart MModel := by
  simp

/-! ### Operational lemmas and verification of $\mathcal{M} \models \mathsf{Q} + \Theta$ -/

/-- Lemma (`cantor_robinson.tex`, lines 1353–1357): `mSucc` is injective into
`MModel \ {Sum.inl 0}`, and `mPred` is a right inverse on nonzero elements. -/
theorem mSucc_injective : Function.Injective mSucc := by
  rintro (m | g) (n | h) eq
  · simp only [mSucc_inl, Sum.inl.injEq] at eq; exact congrArg Sum.inl (Nat.succ.inj eq)
  · simp at eq
  · simp at eq
  · simp only [mSucc_inr, Sum.inr.injEq, tSucc_inj] at eq; exact congrArg Sum.inr eq

theorem mSucc_ne_zero (g : MModel) : mSucc g ≠ Sum.inl 0 := by
  cases g <;> simp

theorem mSucc_mPred {g : MModel} (hg : g ≠ Sum.inl 0) : mSucc (mPred g) = g := by
  rcases g with (_ | n) | g
  · exact absurd rfl hg
  · simp
  · simp

theorem eq_zero_or_exists_mSucc (g : MModel) : g = Sum.inl 0 ∨ ∃ h : MModel, g = mSucc h := by
  rcases g with (_ | n) | g
  · exact Or.inl rfl
  · exact Or.inr ⟨Sum.inl n, by simp⟩
  · exact Or.inr ⟨Sum.inr (tPred g), by simp⟩

/-- Lemma (`cantor_robinson.tex`, lines 1461–1480), clause (1): non-standard addition on
`MModel` is injective. -/
theorem mAdd_nonstd_injective {u₁ v₁ u₂ v₂ : MModel}
    (hu₁ : u₁ ∉ stdPart MModel) (hv₁ : v₁ ∉ stdPart MModel)
    (hu₂ : u₂ ∉ stdPart MModel) (hv₂ : v₂ ∉ stdPart MModel)
    (h : qAdd MModel u₁ v₁ = qAdd MModel u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  rcases notMem_stdPart_mModel_iff.mp hu₁ with ⟨g₁, rfl⟩
  rcases notMem_stdPart_mModel_iff.mp hv₁ with ⟨h₁, rfl⟩
  rcases notMem_stdPart_mModel_iff.mp hu₂ with ⟨g₂, rfl⟩
  rcases notMem_stdPart_mModel_iff.mp hv₂ with ⟨h₂, rfl⟩
  simp only [qAdd_mModel, mAdd_inr_inr, Sum.inr.injEq, Subtype.mk.injEq, bPair_inj] at h
  exact ⟨congrArg Sum.inr (Subtype.ext h.1), congrArg Sum.inr (Subtype.ext h.2)⟩

private def nonstdToTSet : ↥(stdPart MModel)ᶜ ≃ ↥TSet where
  toFun x := match hx : x.1 with
    | Sum.inl n => absurd (mem_stdPart_mModel_iff.mpr ⟨n, hx⟩) x.2
    | Sum.inr g => g
  invFun g := ⟨Sum.inr g, sum_inr_notMem_stdPart_mModel g⟩
  left_inv x := by
    rcases x with ⟨n | g, hx⟩
    · exact absurd (mem_stdPart_mModel_iff.mpr ⟨n, rfl⟩) hx
    · rfl
  right_inv _ := rfl

private theorem nonstdToTSet_add_coe (x y : ↥(stdPart MModel)ᶜ) :
    (nonstdToTSet ⟨qAdd MModel x.1 y.1, by
      rcases x with ⟨_ | g, hx⟩
      · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hx
      rcases y with ⟨_ | h, hy⟩
      · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hy
      simp⟩).1 = bPair (nonstdToTSet x).1 (nonstdToTSet y).1 := by
  rcases x with ⟨_ | g, hx⟩
  · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hx
  rcases y with ⟨_ | h, hy⟩
  · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hy
  simp [nonstdToTSet]

private theorem realize_binMagma_nonstd_eq {α : Type*} (t : binMagmaLang.Term α)
    (w : α → ↥(stdPart MModel)ᶜ) :
    (nonstdToTSet (@Term.realize binMagmaLang ↥(stdPart MModel)ᶜ
      (mkBinMagmaStructure (fun x y ↦ ⟨qAdd MModel x.1 y.1, by
        rcases x with ⟨_ | g, hx⟩
        · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hx
        rcases y with ⟨_ | h, hy⟩
        · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hy
        simp⟩)) _ w t)).1 =
      @Term.realize binMagmaLang BModel (mkBinMagmaStructure bPair) _
        (fun a ↦ (nonstdToTSet (w a)).1) t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f
    have hts : ts = ![ts 0, ts 1] := by
      funext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j) i
    rw [hts, ← binOpTerm_def, realize_binOpTerm, realize_binOpTerm]
    rw [← ih 0, ← ih 1]
    exact nonstdToTSet_add_coe _ _

/-- Lemma (`cantor_robinson.tex`, lines 1461–1480), clause (2): non-standard addition on `MModel`
satisfies `IsAcyclicBinOp`. -/
theorem mAdd_nonstd_acyclic :
    IsAcyclicBinOp (fun x y : ↥(stdPart MModel)ᶜ ↦
      ⟨qAdd MModel x.1 y.1, by
        rcases x with ⟨_ | g, hx⟩
        · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hx
        rcases y with ⟨_ | h, hy⟩
        · exact absurd (mem_stdPart_mModel_iff.mpr ⟨_, rfl⟩) hy
        simp⟩) := by
  rw [isAcyclicBinOp_iff]
  intro ℓ t ht w i heq
  have hval := congrArg (fun z : ↥(stdPart MModel)ᶜ ↦ (nonstdToTSet z).1) heq
  rw [realize_binMagma_nonstd_eq] at hval
  exact isAcyclicBinOp_iff.mp isAcyclicBinOp_bPair ℓ t ht (fun j ↦ (nonstdToTSet (w j)).1) i hval

/-- Lemma (`cantor_robinson.tex`, lines 1461–1480), clause (3): standard elements commute with
all elements of `MModel` under `mAdd`. -/
theorem mAdd_nat_comm (m : ℕ) (g : MModel) : mAdd (Sum.inl m) g = mAdd g (Sum.inl m) := by
  cases g with
  | inl n => simp [Nat.add_comm]
  | inr g => simp

/-- Lemma (`cantor_robinson.tex`, lines 1461–1480), clause (4): `g + 0 = g`. -/
theorem mAdd_zero (g : MModel) : mAdd g (Sum.inl 0) = g := by
  cases g <;> simp

/-- Lemma (`cantor_robinson.tex`, lines 1461–1480), clause (5): `g₀ + S g₁ = S (g₀ + g₁)`. -/
theorem mAdd_mSucc (g₀ g₁ : MModel) : mAdd g₀ (mSucc g₁) = mSucc (mAdd g₀ g₁) := by
  rcases g₀ with m₀ | g₀ <;> rcases g₁ with m₁ | g₁
  · simp [Nat.add_assoc]
  · simp only [mSucc_inr, mAdd_inl_inr, Sum.inr.injEq]
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  · simp only [mSucc_inl, mAdd_inr_inl, mSucc_inr, Sum.inr.injEq]
    rw [Function.iterate_succ_apply']
  · simp

/-- Lemma (`cantor_robinson.tex`, lines 1582–1590), clause (1): `g * 0 = 0`. -/
theorem mMul_zero (g : MModel) : mMul g (Sum.inl 0) = Sum.inl 0 := by
  cases g <;> simp

/-- Lemma (`cantor_robinson.tex`, lines 1582–1590), clause (2): `g₀ * S g₁ = g₀ * g₁ + g₀`. -/
theorem mMul_mSucc (g₀ g₁ : MModel) : mMul g₀ (mSucc g₁) = mAdd (mMul g₀ g₁) g₀ := by
  rcases g₀ with m₀ | g₀ <;> rcases g₁ with (_ | m₁) | g₁
  · simp
  · simp [Nat.mul_succ]
  · simp only [mSucc_inr, mMul_inl_inr, mAdd_inr_inl, Sum.inr.injEq, tChi_tSucc]
    have hit : ∀ (k : ℕ) (n : ℕ) (r : ℤ),
        tSucc^[k] ⟨dConst n r, dConst_mem_TSet n r⟩ =
          ⟨dConst n (r + k), dConst_mem_TSet n (r + k)⟩ := by
      intro k
      induction k with
      | zero => intro n r; simp
      | succ k ih =>
        intro n r
        rw [Function.iterate_succ_apply', ih, tSucc_dConst, Nat.cast_succ, add_assoc]
    rw [hit m₀ 0 (m₀ * tChi g₁)]
    exact Subtype.ext (congrArg (dConst 0) (by rw [Int.mul_add, mul_one]))
  · simp
  · simp [aMap_add_two]
  · simp [tChi_tSucc, rMap_add_one]

/-- The tree model `MModel` satisfies Robinson's arithmetic $\mathsf{Q}$. -/
instance instModelQTheoryMModel : MModel ⊨ qTheory := by
  rw [models_qTheory_iff]
  simp only [qSucc_mModel, qZero_mModel, qAdd_mModel, qMul_mModel]
  exact ⟨fun x y hxy heq ↦ hxy (mSucc_injective heq), mSucc_ne_zero, eq_zero_or_exists_mSucc,
    mAdd_zero, mAdd_mSucc, mMul_zero, mMul_mSucc⟩

/-- Theorem (`cantor_robinson.tex`, lines 1662–1664): the constructed tree model `MModel` satisfies
$\mathsf{Q} + \Theta$. -/
instance instModelQThetaTheoryMModel : MModel ⊨ qThetaTheory := by
  refine models_qThetaTheory_of_treeModel MModel ?_ ?_ ?_
  · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ heq
    exact mAdd_nonstd_injective hu₁ hv₁ hu₂ hv₂ heq
  · exact mAdd_nonstd_acyclic
  · intro m w _
    simpa only [qAdd_mModel, natEmbed_mModel] using mAdd_nat_comm m w

/-- `MModel` has non-commutative addition: `d^0_0 + d^0_1 ≠ d^0_1 + d^0_0`. -/
theorem mModel_add_noncomm : ∃ a b : MModel, qAdd MModel a b ≠ qAdd MModel b a := by
  refine ⟨Sum.inr ⟨dConst 0 0, dConst_mem_TSet 0 0⟩,
    Sum.inr ⟨dConst 1 0, dConst_mem_TSet 1 0⟩, ?_⟩
  simp

end Papers.arxiv_2509_15191
