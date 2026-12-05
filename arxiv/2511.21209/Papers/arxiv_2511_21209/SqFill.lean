module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee-Jian Tan, Andreas Nuyts, Dominique
   Devriese, "Towards Computational UIP in Cubical Agda", arXiv:2511.21209,
   https://arxiv.org/abs/2511.21209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21209.SqAlign

/-!
# Homogeneous Square-Filling (`SqFill`): Sections 4.1–4.2

This module formalizes Definitions 4.2–4.3, Remark 4.4, and Proposition 4.5 from `arXiv:2511.21209`:
the h-level structures (`IsContr`, `IsProp`, `IsSet`), general and homogeneous hollow/filled
squares (`HollowSquare`, `FilledSquare`, `HomogHollowSquare`, `FilledHomogSquare`), the
square-filling property `SqFill`, coordinate symmetries (Remark 4.4), and the logical equivalence
`IsSet ↔ SqFill` (Proposition 4.5, proved via Lemma 4.6 `pathToPathP`).

## Main definitions

* `Papers.arxiv_2511_21209.IsContr`, `IsProp`, `Path2`, `IsSet`: h-level structures
  (Definition 4.2).
* `Papers.arxiv_2511_21209.HollowSquare`, `FilledSquare`: general heterogeneous hollow and filled
  squares over a 2-cube context `γ : Γ.obj (op ⟨n + 2⟩)`.
* `Papers.arxiv_2511_21209.HomogHollowSquare`, `FilledHomogSquare`, `SqFill`: homogeneous hollow
  squares and the square-filling property (Definition 4.3).

## Main results

* `Papers.arxiv_2511_21209.sqFill_transpose_equiv`, `sqFill_revX_equiv`, `sqFill_revY_equiv`
  (**Remark 4.4**): equivalence of all coordinate-swapped and reversed square formulations.
* `Papers.arxiv_2511_21209.isSetToSqFill`, `sqFillToIsSet`, `isSet_iff_sqFill`
  (**Proposition 4.5**): logical equivalence between `IsSet A` (UIP) and `SqFill A`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

universe u v

/-! ### Definition 4.2: Contractibility, Propositions, and Sets (UIP) -/

/-- A cubical type `A` is contractible (`isContr A`): it has a natural center and a natural
contraction path to every element. -/
structure IsContr {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) : Type (max u v) where
  /-- Natural center of contraction. -/
  center : DepPresheaf.Tm A
  /-- Contraction path from `center` to any element `a`. -/
  contract : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ), Path A (center.app γ) a
  /-- Naturality of the contraction path. -/
  natural : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ),
    ((contract a).subst σ).val ≍ (contract (A.subst σ a)).val

/-- A cubical type `A` is a mere proposition (`isProp A`): any two elements are naturally
connected by a path. -/
structure IsProp {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) : Type (max u v) where
  /-- Path connecting any two elements `x` and `y`. -/
  prop : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (x y : A.obj γ), Path A x y
  /-- Naturality of the connecting path under cube substitutions. -/
  natural : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (x y : A.obj γ),
    ((prop x y).subst σ).val ≍ (prop (A.subst σ x) (A.subst σ y)).val

/-- A 2-path `p ≡ q` between parallel homogeneous paths `p, q : Path A x y` (a square with
reflexive top/bottom sides `refl x`, `refl y`, Figure 5 of `arXiv:2511.21209`). -/
@[ext]
structure Path2 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ} (p q : Path A x y) : Type v where
  /-- Underlying 2-cube over the doubly weakened context `weaken2 n`. -/
  val : A.obj (CubicalSet.restrict (CubeHom.weaken2 n) γ)
  /-- Left boundary (`i = 0`) is `p`. -/
  atL : A.subst (CubeHom.faceL n) val ≍ p.val
  /-- Right boundary (`i = 1`) is `q`. -/
  atR : A.subst (CubeHom.faceR n) val ≍ q.val
  /-- Upper boundary (`j = 0`) is `refl x`. -/
  atU : A.subst (CubeHom.faceU n) val ≍ (Path.refl A x).val
  /-- Lower boundary (`j = 1`) is `refl y`. -/
  atD : A.subst (CubeHom.faceD n) val ≍ (Path.refl A y).val

/-- **Definition 4.2** (Uniqueness of Identity Proofs / `isSet`, `paper.md` line 284):
A type `A` has UIP (`IsSet A`) if for every stage `(n, γ)`, any two elements `x y : A γ`, and any
two paths `p q : Path A x y`, there is a natural 2-path `Path2 A p q`. -/
structure IsSet {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) : Type (max u v) where
  /-- Natural 2-path filling any parallel pair of paths `p, q : Path A x y`. -/
  set : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ} (p q : Path A x y), Path2 A p q
  /-- Naturality of the 2-path under cube substitutions. -/
  natural : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ}
    (p q : Path A x y),
    A.subst (CubeHom.lift2 σ) (set p q).val ≍ (set (p.subst σ) (q.subst σ)).val

/-! ### Definition 4.3: Hollow Squares, Filled Squares, and `SqFill` -/

/-- A general (possibly heterogeneous) hollow square in `A` over a 2-cube context
`γ : Γ.obj (op ⟨n + 2⟩)` (used for both Definition 4.3 and Definition 4.12). -/
@[ext]
structure HollowSquare {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 2⟩)) : Type v where
  /-- Upper-left corner `(0, 0)`. -/
  lu : A.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) γ)
  /-- Upper-right corner `(1, 0)`. -/
  ru : A.obj (CubicalSet.restrict (CubeHom.inst2 ⊤ ⊥) γ)
  /-- Lower-left corner `(0, 1)`. -/
  ld : A.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊤) γ)
  /-- Lower-right corner `(1, 1)`. -/
  rd : A.obj (CubicalSet.restrict (CubeHom.inst2 ⊤ ⊤) γ)
  /-- Left edge `(0, j)`. -/
  l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)
  /-- Right edge `(1, j)`. -/
  r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)
  /-- Upper edge `(i, 0)`. -/
  u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)
  /-- Lower edge `(i, 1)`. -/
  d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)
  /-- Left edge at `j = 0` equals `lu`. -/
  l_at0 : A.subst (CubeHom.inst0 n) l ≍ lu
  /-- Left edge at `j = 1` equals `ld`. -/
  l_at1 : A.subst (CubeHom.inst1 n) l ≍ ld
  /-- Right edge at `j = 0` equals `ru`. -/
  r_at0 : A.subst (CubeHom.inst0 n) r ≍ ru
  /-- Right edge at `j = 1` equals `rd`. -/
  r_at1 : A.subst (CubeHom.inst1 n) r ≍ rd
  /-- Upper edge at `i = 0` equals `lu`. -/
  u_at0 : A.subst (CubeHom.inst0 n) u ≍ lu
  /-- Upper edge at `i = 1` equals `ru`. -/
  u_at1 : A.subst (CubeHom.inst1 n) u ≍ ru
  /-- Lower edge at `i = 0` equals `ld`. -/
  d_at0 : A.subst (CubeHom.inst0 n) d ≍ ld
  /-- Lower edge at `i = 1` equals `rd`. -/
  d_at1 : A.subst (CubeHom.inst1 n) d ≍ rd

namespace HollowSquare

/-- Reindexing a `HollowSquare A γ` along `σ : m ⟶ n` via `CubeHom.lift2 σ`. -/
def subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)}
    (sq : HollowSquare A γ) : HollowSquare A (CubicalSet.restrict (CubeHom.lift2 σ) γ) where
  lu := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.comp_inst2, CubeHom.eval_bot]) (A.subst σ sq.lu)
  ru := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.comp_inst2, CubeHom.eval_top, CubeHom.eval_bot]) (A.subst σ sq.ru)
  ld := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.comp_inst2, CubeHom.eval_bot, CubeHom.eval_top]) (A.subst σ sq.ld)
  rd := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.comp_inst2, CubeHom.eval_top]) (A.subst σ sq.rd)
  l := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.faceL_comp_lift2])
    (A.subst (CubeHom.lift σ) sq.l)
  r := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.faceR_comp_lift2])
    (A.subst (CubeHom.lift σ) sq.r)
  u := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.faceU_comp_lift2])
    (A.subst (CubeHom.lift σ) sq.u)
  d := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.faceD_comp_lift2])
    (A.subst (CubeHom.lift σ) sq.d)
  l_at0 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift σ) sq.l).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst0 n) sq.l) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceL]) sq.l_at0) ?_
    exact (A.castObj_heq _ _).symm
  l_at1 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift σ) sq.l).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst1 n) sq.l) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceL]) sq.l_at1) ?_
    exact (A.castObj_heq _ _).symm
  r_at0 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift σ) sq.r).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst0 n) sq.r) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceR]) sq.r_at0) ?_
    exact (A.castObj_heq _ _).symm
  r_at1 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift σ) sq.r).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst1 n) sq.r) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceR]) sq.r_at1) ?_
    exact (A.castObj_heq _ _).symm
  u_at0 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift σ) sq.u).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst0 n) sq.u) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU]) sq.u_at0) ?_
    exact (A.castObj_heq _ _).symm
  u_at1 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift σ) sq.u).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst1 n) sq.u) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU]) sq.u_at1) ?_
    exact (A.castObj_heq _ _).symm
  d_at0 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift σ) sq.d).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst0 n) sq.d) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD]) sq.d_at0) ?_
    exact (A.castObj_heq _ _).symm
  d_at1 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift σ) sq.d).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst1 n) sq.d) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceD]) sq.d_at1) ?_
    exact (A.castObj_heq _ _).symm

/-- Casting a `HollowSquare` along an equality of 2-cube contexts `γ₁ = γ₂`. -/
def castCtx {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    HollowSquare A γ₂ :=
  hγ ▸ sq

/-- `castCtx` preserves the square up to `HEq`. -/
theorem castCtx_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    sq.castCtx hγ ≍ sq := by
  subst hγ; exact HEq.rfl

/-- `subst` acts on `lu` by `A.subst σ`. -/
theorem subst_lu_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).lu ≍ A.subst σ sq.lu := A.castObj_heq _ _

/-- `subst` acts on `ru` by `A.subst σ`. -/
theorem subst_ru_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).ru ≍ A.subst σ sq.ru := A.castObj_heq _ _

/-- `subst` acts on `ld` by `A.subst σ`. -/
theorem subst_ld_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).ld ≍ A.subst σ sq.ld := A.castObj_heq _ _

/-- `subst` acts on `rd` by `A.subst σ`. -/
theorem subst_rd_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).rd ≍ A.subst σ sq.rd := A.castObj_heq _ _

/-- `subst` acts on `l` by `A.subst (CubeHom.lift σ)`. -/
theorem subst_l_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).l ≍ A.subst (CubeHom.lift σ) sq.l := A.castObj_heq _ _

/-- `subst` acts on `r` by `A.subst (CubeHom.lift σ)`. -/
theorem subst_r_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).r ≍ A.subst (CubeHom.lift σ) sq.r := A.castObj_heq _ _

/-- `subst` acts on `u` by `A.subst (CubeHom.lift σ)`. -/
theorem subst_u_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).u ≍ A.subst (CubeHom.lift σ) sq.u := A.castObj_heq _ _

/-- `subst` acts on `d` by `A.subst (CubeHom.lift σ)`. -/
theorem subst_d_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) :
    (sq.subst σ).d ≍ A.subst (CubeHom.lift σ) sq.d := A.castObj_heq _ _

/-- `castCtx` preserves `lu` up to `HEq`. -/
theorem castCtx_lu_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).lu ≍ sq.lu := by subst hγ; exact HEq.rfl

/-- `castCtx` preserves `ru` up to `HEq`. -/
theorem castCtx_ru_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).ru ≍ sq.ru := by subst hγ; exact HEq.rfl

/-- `castCtx` preserves `ld` up to `HEq`. -/
theorem castCtx_ld_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).ld ≍ sq.ld := by subst hγ; exact HEq.rfl

/-- `castCtx` preserves `rd` up to `HEq`. -/
theorem castCtx_rd_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).rd ≍ sq.rd := by subst hγ; exact HEq.rfl

/-- `castCtx` preserves `l` up to `HEq`. -/
theorem castCtx_l_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).l ≍ sq.l := by subst hγ; exact HEq.rfl

/-- `castCtx` preserves `r` up to `HEq`. -/
theorem castCtx_r_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).r ≍ sq.r := by subst hγ; exact HEq.rfl

/-- `castCtx` preserves `u` up to `HEq`. -/
theorem castCtx_u_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).u ≍ sq.u := by subst hγ; exact HEq.rfl

/-- `castCtx` preserves `d` up to `HEq`. -/
theorem castCtx_d_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂) (sq : HollowSquare A γ₁) :
    (sq.castCtx hγ).d ≍ sq.d := by subst hγ; exact HEq.rfl

/-- Heterogeneous extensionality for `HollowSquare`. -/
theorem heq_of_fields {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} (hγ : γ₁ = γ₂)
    {sq₁ : HollowSquare A γ₁} {sq₂ : HollowSquare A γ₂}
    (hlu : sq₁.lu ≍ sq₂.lu) (hru : sq₁.ru ≍ sq₂.ru)
    (hld : sq₁.ld ≍ sq₂.ld) (hrd : sq₁.rd ≍ sq₂.rd)
    (hl : sq₁.l ≍ sq₂.l) (hr : sq₁.r ≍ sq₂.r)
    (hu : sq₁.u ≍ sq₂.u) (hd : sq₁.d ≍ sq₂.d) :
    sq₁ ≍ sq₂ := by
  subst hγ
  apply heq_of_eq
  ext
  · exact eq_of_heq hlu
  · exact eq_of_heq hru
  · exact eq_of_heq hld
  · exact eq_of_heq hrd
  · exact eq_of_heq hl
  · exact eq_of_heq hr
  · exact eq_of_heq hu
  · exact eq_of_heq hd

end HollowSquare

/-- A filling of a general hollow square `sq : HollowSquare A γ`. -/
@[ext]
structure FilledSquare {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} (sq : HollowSquare A γ) : Type v where
  /-- Filling 2-cube in `A.obj γ`. -/
  val : A.obj γ
  /-- Left boundary matches `sq.l`. -/
  atL : A.subst (CubeHom.faceL n) val = sq.l
  /-- Right boundary matches `sq.r`. -/
  atR : A.subst (CubeHom.faceR n) val = sq.r
  /-- Upper boundary matches `sq.u`. -/
  atU : A.subst (CubeHom.faceU n) val = sq.u
  /-- Lower boundary matches `sq.d`. -/
  atD : A.subst (CubeHom.faceD n) val = sq.d

/-- A homogeneous hollow square in `A` at a fixed stage `γ : Γ.obj (op ⟨n⟩)`
(Definition 4.3, `paper.md` lines 309–321). -/
@[ext]
structure HomogHollowSquare {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) : Type v where
  /-- Upper-left corner `lu : A`. -/
  lu : A.obj γ
  /-- Upper-right corner `ru : A`. -/
  ru : A.obj γ
  /-- Lower-left corner `ld : A`. -/
  ld : A.obj γ
  /-- Lower-right corner `rd : A`. -/
  rd : A.obj γ
  /-- Left edge `l : lu ≡_A ld`. -/
  l : Path A lu ld
  /-- Right edge `r : ru ≡_A rd`. -/
  r : Path A ru rd
  /-- Upper edge `u : lu ≡_A ru`. -/
  u : Path A lu ru
  /-- Lower edge `d : ld ≡_A rd`. -/
  d : Path A ld rd

namespace HomogHollowSquare

/-- Reindexing a `HomogHollowSquare A γ` along a cube morphism `σ : m ⟶ n`. -/
@[expose]
def subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare A γ) : HomogHollowSquare A (CubicalSet.restrict σ γ) where
  lu := A.subst σ sq.lu
  ru := A.subst σ sq.ru
  ld := A.subst σ sq.ld
  rd := A.subst σ sq.rd
  l := sq.l.subst σ
  r := sq.r.subst σ
  u := sq.u.subst σ
  d := sq.d.subst σ

/-- Upper-left corner of `sq.subst σ`. -/
theorem subst_lu {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).lu = A.subst σ sq.lu := by rfl

/-- Upper-right corner of `sq.subst σ`. -/
theorem subst_ru {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).ru = A.subst σ sq.ru := by rfl

/-- Lower-left corner of `sq.subst σ`. -/
theorem subst_ld {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).ld = A.subst σ sq.ld := by rfl

/-- Lower-right corner of `sq.subst σ`. -/
theorem subst_rd {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).rd = A.subst σ sq.rd := by rfl

/-- Left edge of `sq.subst σ`. -/
theorem subst_l {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).l = sq.l.subst σ := by rfl

/-- Right edge of `sq.subst σ`. -/
theorem subst_r {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).r = sq.r.subst σ := by rfl

/-- Upper edge of `sq.subst σ`. -/
theorem subst_u {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).u = sq.u.subst σ := by rfl

/-- Lower edge of `sq.subst σ`. -/
theorem subst_d {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    (sq.subst σ).d = sq.d.subst σ := by rfl

/-- Heterogeneous extensionality for `HomogHollowSquare`. -/
theorem heq_of_fields {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {sq₁ : HomogHollowSquare A γ₁} {sq₂ : HomogHollowSquare A γ₂}
    (hlu : sq₁.lu ≍ sq₂.lu) (hru : sq₁.ru ≍ sq₂.ru)
    (hld : sq₁.ld ≍ sq₂.ld) (hrd : sq₁.rd ≍ sq₂.rd)
    (hl : sq₁.l.val ≍ sq₂.l.val) (hr : sq₁.r.val ≍ sq₂.r.val)
    (hu : sq₁.u.val ≍ sq₂.u.val) (hd : sq₁.d.val ≍ sq₂.d.val) :
    sq₁ ≍ sq₂ := by
  subst hγ
  apply heq_of_eq
  cases sq₁
  cases sq₂
  dsimp only at *
  cases eq_of_heq hlu
  cases eq_of_heq hru
  cases eq_of_heq hld
  cases eq_of_heq hrd
  congr 1
  · exact Path.ext (eq_of_heq hl)
  · exact Path.ext (eq_of_heq hr)
  · exact Path.ext (eq_of_heq hu)
  · exact Path.ext (eq_of_heq hd)

/-- Transposing `(i, j) ↦ (j, i)` on a homogeneous hollow square (Remark 4.4). -/
def transpose {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) : HomogHollowSquare A γ where
  lu := sq.lu
  ru := sq.ld
  ld := sq.ru
  rd := sq.rd
  l := sq.u
  r := sq.d
  u := sq.l
  d := sq.r

/-- Reversing the horizontal coordinate `i ↦ ~i` on a homogeneous hollow square (Remark 4.4). -/
def revX {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) : HomogHollowSquare A γ where
  lu := sq.ru
  ru := sq.lu
  ld := sq.rd
  rd := sq.ld
  l := sq.r
  r := sq.l
  u := sq.u.symm
  d := sq.d.symm

/-- Reversing the vertical coordinate `j ↦ ~j` on a homogeneous hollow square (Remark 4.4). -/
def revY {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) : HomogHollowSquare A γ where
  lu := sq.ld
  ru := sq.rd
  ld := sq.lu
  rd := sq.ru
  l := sq.l.symm
  r := sq.r.symm
  u := sq.d
  d := sq.u

end HomogHollowSquare

/-- A filling of a homogeneous hollow square `sq : HomogHollowSquare A γ` (Definition 4.3). -/
@[ext]
structure FilledHomogSquare {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) : Type v where
  /-- Underlying 2-cube over `CubicalSet.restrict (CubeHom.weaken2 n) γ`. -/
  val : A.obj (CubicalSet.restrict (CubeHom.weaken2 n) γ)
  /-- Left boundary (`i = 0`) equals `sq.l`. -/
  atL : A.subst (CubeHom.faceL n) val ≍ sq.l.val
  /-- Right boundary (`i = 1`) equals `sq.r`. -/
  atR : A.subst (CubeHom.faceR n) val ≍ sq.r.val
  /-- Upper boundary (`j = 0`) equals `sq.u`. -/
  atU : A.subst (CubeHom.faceU n) val ≍ sq.u.val
  /-- Lower boundary (`j = 1`) equals `sq.d`. -/
  atD : A.subst (CubeHom.faceD n) val ≍ sq.d.val

/-- **Definition 4.3** (Square-Filling Property `SqFill`, `paper.md` line 309):
A type `A` has `SqFill A` if every homogeneous hollow square at every stage `(n, γ)` has a
natural filling. -/
structure SqFill {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) : Type (max u v) where
  /-- Filling operator for homogeneous hollow squares. -/
  fill : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ), FilledHomogSquare A sq
  /-- Strict naturality of the filling operator under cube substitutions. -/
  natural : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare A γ),
    A.subst (CubeHom.lift2 σ) (fill sq).val ≍ (fill (sq.subst σ)).val

/-- Heterogeneous congruence for `SqFill.fill` along equal contexts and squares. -/
theorem SqFill.fill_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} (hA : SqFill A) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {sq₁ : HomogHollowSquare A γ₁} {sq₂ : HomogHollowSquare A γ₂} (hsq : sq₁ ≍ sq₂) :
    (hA.fill sq₁).val ≍ (hA.fill sq₂).val := by
  subst hγ; cases hsq; exact HEq.rfl

/-! ### Remark 4.4: Equivalence of Coordinate-Swapped and Reversed Formulations -/

/-- Transforming a filling of `sq.transpose` into a filling of `sq` via `swapLast`. -/
def FilledHomogSquare.ofTranspose {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {sq : HomogHollowSquare A γ}
    (f : FilledHomogSquare A sq.transpose) : FilledHomogSquare A sq where
  val := A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.swapLast_comp_weaken2])
    (A.subst (CubeHom.swapLast n) f.val)
  atL := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceL n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceL n) (CubeHom.swapLast n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceL_comp_swapLast n) rfl HEq.rfl) f.atU
  atR := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceR n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceR n) (CubeHom.swapLast n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceR_comp_swapLast n) rfl HEq.rfl) f.atD
  atU := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceU n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceU n) (CubeHom.swapLast n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceU_comp_swapLast n) rfl HEq.rfl) f.atL
  atD := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceD n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceD n) (CubeHom.swapLast n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceD_comp_swapLast n) rfl HEq.rfl) f.atR

/-- **Remark 4.4** (coordinate transposition, `paper.md` line 323):
Filling `sq` is equivalent to filling `sq.transpose` (top-to-bottom vs. left-to-right). -/
def sqFill_transpose_equiv {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    FilledHomogSquare A sq ≃ FilledHomogSquare A sq.transpose where
  toFun f := FilledHomogSquare.ofTranspose (sq := sq.transpose) f
  invFun f := FilledHomogSquare.ofTranspose f
  left_inv f := by
    ext
    apply eq_of_heq
    unfold FilledHomogSquare.ofTranspose
    dsimp only
    refine HEq.trans (A.castObj_heq _ _) ?_
    refine HEq.trans (A.subst_castObj_heq (CubeHom.swapLast n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.swapLast n) (CubeHom.swapLast n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.swapLast_comp_swapLast n) rfl HEq.rfl) (A.subst_id f.val)
  right_inv f := by
    ext
    apply eq_of_heq
    unfold FilledHomogSquare.ofTranspose
    dsimp only
    refine HEq.trans (A.castObj_heq _ _) ?_
    refine HEq.trans (A.subst_castObj_heq (CubeHom.swapLast n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.swapLast n) (CubeHom.swapLast n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.swapLast_comp_swapLast n) rfl HEq.rfl) (A.subst_id f.val)

/-- Transforming a filling of `sq.revX` into a filling of `sq` via `revX`. -/
def FilledHomogSquare.ofRevX {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {sq : HomogHollowSquare A γ}
    (f : FilledHomogSquare A sq.revX) : FilledHomogSquare A sq where
  val := A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.revX_comp_weaken2])
    (A.subst (CubeHom.revX n) f.val)
  atL := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceL n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceL n) (CubeHom.revX n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceL_comp_revX n) rfl HEq.rfl) f.atR
  atR := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceR n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceR n) (CubeHom.revX n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceR_comp_revX n) rfl HEq.rfl) f.atL
  atU := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceU n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceU n) (CubeHom.revX n) f.val).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.faceU_comp_revX n) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.faceU n) f.val) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceU_comp_weaken2]) f.atU) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken]) sq.u.symm_val_heq) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.revLast n) sq.u.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.revLast_comp_revLast n) rfl HEq.rfl) (A.subst_id sq.u.val)
  atD := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceD n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceD n) (CubeHom.revX n) f.val).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.faceD_comp_revX n) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.faceD n) f.val) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceD_comp_weaken2]) f.atD) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken]) sq.d.symm_val_heq) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.revLast n) sq.d.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.revLast_comp_revLast n) rfl HEq.rfl) (A.subst_id sq.d.val)

/-- **Remark 4.4** (horizontal reversal, `paper.md` line 323):
Filling `sq` is equivalent to filling `sq.revX`. -/
def sqFill_revX_equiv {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    FilledHomogSquare A sq ≃ FilledHomogSquare A sq.revX where
  toFun f :=
    have hsq : sq.revX.revX = sq := by
      cases sq with | mk lu ru ld rd l r u d =>
      dsimp only [HomogHollowSquare.revX]
      congr 1 <;> exact Path.ext (eq_of_heq (by
        refine HEq.trans (Path.symm_val_heq _) ?_
        refine HEq.trans (A.subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken]) (Path.symm_val_heq _)) ?_
        refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.revLast n) _).symm ?_
        exact HEq.trans (A.subst_heq (CubeHom.revLast_comp_revLast n) rfl HEq.rfl) (A.subst_id _)))
    FilledHomogSquare.ofRevX (sq := sq.revX) (hsq.symm ▸ f)
  invFun f := FilledHomogSquare.ofRevX f
  left_inv f := by
    ext
    apply eq_of_heq
    unfold FilledHomogSquare.ofRevX
    dsimp only
    have hrec : ∀ {sq₁ sq₂ : HomogHollowSquare A γ} (h : sq₁ = sq₂)
        (g : FilledHomogSquare A sq₁), (h ▸ g).val = g.val := by
      rintro _ _ rfl _; rfl
    refine HEq.trans (A.castObj_heq _ _) ?_
    refine HEq.trans (A.subst_castObj_heq (CubeHom.revX n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revX n) (CubeHom.revX n) _).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.revX_comp_revX n) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_id _) ?_
    exact heq_of_eq (hrec _ f)
  right_inv f := by
    ext
    apply eq_of_heq
    unfold FilledHomogSquare.ofRevX
    dsimp only
    have hrec : ∀ {sq₁ sq₂ : HomogHollowSquare A γ} (h : sq₁ = sq₂)
        (g : FilledHomogSquare A sq₁), (h ▸ g).val = g.val := by
      rintro _ _ rfl _; rfl
    refine HEq.trans (A.castObj_heq _ _) ?_
    rw [hrec]
    refine HEq.trans (A.subst_castObj_heq (CubeHom.revX n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revX n) (CubeHom.revX n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.revX_comp_revX n) rfl HEq.rfl) (A.subst_id f.val)

/-- Transforming a filling of `sq.revY` into a filling of `sq` via `revY`. -/
def FilledHomogSquare.ofRevY {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {sq : HomogHollowSquare A γ}
    (f : FilledHomogSquare A sq.revY) : FilledHomogSquare A sq where
  val := A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.revY_comp_weaken2])
    (A.subst (CubeHom.revY n) f.val)
  atL := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceL n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceL n) (CubeHom.revY n) f.val).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.faceL_comp_revY n) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.faceL n) f.val) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceL_comp_weaken2]) f.atL) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken]) sq.l.symm_val_heq) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.revLast n) sq.l.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.revLast_comp_revLast n) rfl HEq.rfl) (A.subst_id sq.l.val)
  atR := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceR n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceR n) (CubeHom.revY n) f.val).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.faceR_comp_revY n) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.faceR n) f.val) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceR_comp_weaken2]) f.atR) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken]) sq.r.symm_val_heq) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.revLast n) sq.r.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.revLast_comp_revLast n) rfl HEq.rfl) (A.subst_id sq.r.val)
  atU := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceU n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceU n) (CubeHom.revY n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceU_comp_revY n) rfl HEq.rfl) f.atD
  atD := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.faceD n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.faceD n) (CubeHom.revY n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceD_comp_revY n) rfl HEq.rfl) f.atU

/-- **Remark 4.4** (vertical reversal, `paper.md` line 323):
Filling `sq` is equivalent to filling `sq.revY`. -/
def sqFill_revY_equiv {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    FilledHomogSquare A sq ≃ FilledHomogSquare A sq.revY where
  toFun f :=
    have hsq : sq.revY.revY = sq := by
      cases sq with | mk lu ru ld rd l r u d =>
      dsimp only [HomogHollowSquare.revY]
      congr 1 <;> exact Path.ext (eq_of_heq (by
        refine HEq.trans (Path.symm_val_heq _) ?_
        refine HEq.trans (A.subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken]) (Path.symm_val_heq _)) ?_
        refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.revLast n) _).symm ?_
        exact HEq.trans (A.subst_heq (CubeHom.revLast_comp_revLast n) rfl HEq.rfl) (A.subst_id _)))
    FilledHomogSquare.ofRevY (sq := sq.revY) (hsq.symm ▸ f)
  invFun f := FilledHomogSquare.ofRevY f
  left_inv f := by
    ext
    apply eq_of_heq
    unfold FilledHomogSquare.ofRevY
    dsimp only
    have hrec : ∀ {sq₁ sq₂ : HomogHollowSquare A γ} (h : sq₁ = sq₂)
        (g : FilledHomogSquare A sq₁), (h ▸ g).val = g.val := by
      rintro _ _ rfl _; rfl
    refine HEq.trans (A.castObj_heq _ _) ?_
    refine HEq.trans (A.subst_castObj_heq (CubeHom.revY n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revY n) (CubeHom.revY n) _).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.revY_comp_revY n) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_id _) ?_
    exact heq_of_eq (hrec _ f)
  right_inv f := by
    ext
    apply eq_of_heq
    unfold FilledHomogSquare.ofRevY
    dsimp only
    have hrec : ∀ {sq₁ sq₂ : HomogHollowSquare A γ} (h : sq₁ = sq₂)
        (g : FilledHomogSquare A sq₁), (h ▸ g).val = g.val := by
      rintro _ _ rfl _; rfl
    refine HEq.trans (A.castObj_heq _ _) ?_
    rw [hrec]
    refine HEq.trans (A.subst_castObj_heq (CubeHom.revY n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revY n) (CubeHom.revY n) f.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.revY_comp_revY n) rfl HEq.rfl) (A.subst_id f.val)

/-! ### Proposition 4.5: Logical Equivalence of `IsSet` (UIP) and `SqFill` -/

/-- **Proposition 4.5 `(ii) ⇒ (i)`** (`paper.md` line 344):
Every `SqFill` type satisfies UIP (`IsSet`), obtained by specializing `SqFill` to reflexive top
and bottom sides. -/
def sqFillToIsSet {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} (hA : SqFill A) : IsSet A where
  set {n γ x y} p q :=
    let sq : HomogHollowSquare A γ :=
      { lu := x, ru := x, ld := y, rd := y
        l := p, r := q, u := Path.refl A x, d := Path.refl A y }
    let f := hA.fill sq
    { val := f.val, atL := f.atL, atR := f.atR, atU := f.atU, atD := f.atD }
  natural {m n} σ {γ x y} p q := by
    dsimp only
    let sq₀ : HomogHollowSquare A γ :=
      { lu := x, ru := x, ld := y, rd := y, l := p, r := q, u := Path.refl A x, d := Path.refl A y }
    refine HEq.trans (hA.natural σ sq₀) ?_
    have hsq : sq₀.subst σ =
        { lu := A.subst σ x, ru := A.subst σ x, ld := A.subst σ y, rd := A.subst σ y,
          l := p.subst σ, r := q.subst σ,
          u := Path.refl A (A.subst σ x), d := Path.refl A (A.subst σ y) } := by
      apply eq_of_heq
      refine HomogHollowSquare.heq_of_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        HEq.rfl HEq.rfl ?_ ?_
      · refine HEq.trans (Path.subst_val_heq σ (Path.refl A x)) ?_
        rw [Path.refl_val, Path.refl_val]
        refine HEq.trans (A.subst_comp (CubeHom.lift σ) (CubeHom.weaken n) x).symm ?_
        refine HEq.trans (A.subst_heq (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
        exact A.subst_comp (CubeHom.weaken m) σ x
      · refine HEq.trans (Path.subst_val_heq σ (Path.refl A y)) ?_
        rw [Path.refl_val, Path.refl_val]
        refine HEq.trans (A.subst_comp (CubeHom.lift σ) (CubeHom.weaken n) y).symm ?_
        refine HEq.trans (A.subst_heq (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
        exact A.subst_comp (CubeHom.weaken m) σ y
    rw [hsq]

/-- Universal context of pairs `(γ : Γ, (a₀, a₁) : A γ × A γ)` used to form the uniform Kan path
family `Path A a₀ a₁` in Proposition 4.5. -/
private abbrev pairCtx {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) : CubicalSet.{max u v} where
  obj n := Σ γ : Γ.obj (op ⟨(unop n).dim⟩), A.obj γ × A.obj γ
  map f := TypeCat.ofHom fun p ↦
    ⟨CubicalSet.restrict f.unop p.1, (A.subst f.unop p.2.1, A.subst f.unop p.2.2)⟩
  map_id n := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, a₀, a₁⟩ ↦ by
    apply Sigma.ext
    · exact CubicalSet.restrict_id γ
    · have h1 := A.subst_id a₀
      have h2 := A.subst_id a₁
      have hγ := CubicalSet.restrict_id γ
      have hpr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨(unop n).dim⟩)} (h : γ₁ = γ₂)
          {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂},
          x₁ ≍ x₂ → y₁ ≍ y₂ → (x₁, y₁) ≍ (x₂, y₂) := by
        rintro _ _ rfl _ _ _ _ hx hy; cases hx; cases hy; exact HEq.rfl
      exact hpr hγ h1 h2))
  map_comp {X Y Z} f g := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, a₀, a₁⟩ ↦ by
    apply Sigma.ext
    · exact CubicalSet.restrict_comp g.unop f.unop γ
    · have h1 := A.subst_comp g.unop f.unop a₀
      have h2 := A.subst_comp g.unop f.unop a₁
      have hγ := CubicalSet.restrict_comp g.unop f.unop γ
      have hpr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨(unop Z).dim⟩)} (h : γ₁ = γ₂)
          {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂},
          x₁ ≍ x₂ → y₁ ≍ y₂ → (x₁, y₁) ≍ (x₂, y₂) := by
        rintro _ _ rfl _ _ _ _ hx hy; cases hx; cases hy; exact HEq.rfl
      exact hpr hγ h1 h2))

private abbrev pairDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) :
    DepPresheaf.{max u v, v} (pairCtx A) where
  obj p := A.obj p.1
  subst {_ _} σ {_} a := A.subst σ a
  subst_id {_} {_} a := A.subst_id a
  subst_comp {_ _ _} τ σ {_} a := A.subst_comp τ σ a

private abbrev pairKanBase {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) :
    KanType.{max u v, v} (pairCtx A.toDepPresheaf) where
  toDepPresheaf := pairDep A.toDepPresheaf
  hcomp p φ u a₀ hagree :=
    A.hcomp p.1 φ
      { app := fun σ r h ↦ u.app σ r h
        natural := fun τ σ r h ↦ u.natural τ σ r h } a₀ hagree
  hcomp_eq p φ u a₀ hagree hφ := A.hcomp_eq p.1 φ _ a₀ hagree hφ
  subst_hcomp τ p φ u a₀ hagree := by
    refine Eq.trans (A.subst_hcomp τ p.1 φ _ a₀ hagree) ?_
    refine eq_of_heq (A.hcomp_heq rfl rfl (heq_of_eq (PartialTube.ext ?_)) HEq.rfl _ _)
    funext m σ r h
    apply eq_of_heq
    exact HEq.trans (PartialTube.reindex_app_heq _ τ σ r h)
      (PartialTube.reindex_app_heq u τ σ r h).symm
  transp p φ hconst a₀ :=
    A.transp p.1 φ (LineConst.mk fun σ r h ↦ congrArg Sigma.fst (hconst.apply σ r h)) a₀
  transp_eq p φ hconst a₀ hφ := A.transp_eq p.1 φ _ a₀ hφ
  subst_transp τ p φ hconst a₀ := by
    refine HEq.trans (A.subst_transp τ p.1 φ _ a₀) ?_
    refine A.transp_heq rfl rfl _ _ ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    exact (DepPresheaf.castObj_heq (pairDep A.toDepPresheaf) _
      ((pairDep A.toDepPresheaf).subst τ a₀)).symm

private def pairCtxTm0 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) :
    DepPresheaf.Tm (pairDep A) where
  app p := p.2.1
  natural _ _ := rfl

private def pairCtxTm1 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) :
    DepPresheaf.Tm (pairDep A) where
  app p := p.2.2
  natural _ _ := rfl

/-- Uniform Kan family of path types `Path A a₀ a₁` over `pairCtx A`. -/
private abbrev pairPathKan {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) :
    KanType.{max u v, v} (pairCtx A.toDepPresheaf) :=
  KanType.pathType (pairKanBase A)
    (pairCtxTm0 A.toDepPresheaf) (pairCtxTm1 A.toDepPresheaf)

private theorem restrict_pairCtx {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (p : (pairCtx A).obj (op ⟨n⟩)) :
    CubicalSet.restrict (Γ := pairCtx A) σ p =
      ⟨CubicalSet.restrict σ p.1, (A.subst σ p.2.1, A.subst σ p.2.2)⟩ := by rfl

private theorem restrict_inst0_pairLine {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    CubicalSet.restrict (Γ := pairCtx A) (CubeHom.inst0 n)
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, (sq.u.val, sq.d.val)⟩ =
      ⟨γ, (sq.lu, sq.ld)⟩ := by
  rw [restrict_pairCtx]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  · have hγ : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    have hpr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂)
        {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂},
        x₁ ≍ x₂ → y₁ ≍ y₂ → (x₁, y₁) ≍ (x₂, y₂) := by
      rintro _ _ rfl _ _ _ _ hx hy; cases hx; cases hy; exact HEq.rfl
    exact hpr hγ sq.u.at0 sq.d.at0

private theorem restrict_inst1_pairLine {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare A γ) :
    CubicalSet.restrict (Γ := pairCtx A) (CubeHom.inst1 n)
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, (sq.u.val, sq.d.val)⟩ =
      ⟨γ, (sq.ru, sq.rd)⟩ := by
  rw [restrict_pairCtx]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  · have hγ : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    have hpr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂)
        {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂},
        x₁ ≍ x₂ → y₁ ≍ y₂ → (x₁, y₁) ≍ (x₂, y₂) := by
      rintro _ _ rfl _ _ _ _ hx hy; cases hx; cases hy; exact HEq.rfl
    exact hpr hγ sq.u.at1 sq.d.at1

private def toPairPath {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A.toDepPresheaf a₀ a₁) :
    (pairPathKan A).obj ⟨γ, (a₀, a₁)⟩ where
  val := p.val
  at0 := p.at0
  at1 := p.at1

private def ofPairPath {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : (pairPathKan A).obj ⟨γ, (a₀, a₁)⟩) :
    Path A.toDepPresheaf a₀ a₁ where
  val := p.val
  at0 := p.at0
  at1 := p.at1

private def isSetToSqFillLine {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (hA : IsSet A.toDepPresheaf) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare A.toDepPresheaf γ) :
    PathP (pairPathKan A).toDepPresheaf
      (⟨CubicalSet.restrict (CubeHom.weaken n) γ, (sq.u.val, sq.d.val)⟩ :
        (pairCtx A.toDepPresheaf).obj (op ⟨n + 1⟩))
      ((pairPathKan A).toDepPresheaf.castObj (restrict_inst0_pairLine sq).symm
        (toPairPath A sq.l))
      ((pairPathKan A).toDepPresheaf.castObj (restrict_inst1_pairLine sq).symm
        (toPairPath A sq.r)) :=
  let P := pairPathKan A
  let δ : (pairCtx A.toDepPresheaf).obj (op ⟨n + 1⟩) :=
    ⟨CubicalSet.restrict (CubeHom.weaken n) γ, (sq.u.val, sq.d.val)⟩
  let l' : P.obj (CubicalSet.restrict (CubeHom.inst0 n) δ) :=
    P.toDepPresheaf.castObj (restrict_inst0_pairLine sq).symm (toPairPath A sq.l)
  let r' : P.obj (CubicalSet.restrict (CubeHom.inst1 n) δ) :=
    P.toDepPresheaf.castObj (restrict_inst1_pairLine sq).symm (toPairPath A sq.r)
  let tl_raw : P.obj (CubicalSet.restrict (CubeHom.inst1 n) δ) := P.transport δ l'
  let tl : Path A.toDepPresheaf sq.ru sq.rd :=
    ofPairPath A (P.toDepPresheaf.castObj (restrict_inst1_pairLine sq) tl_raw)
  let p2 : Path2 A.toDepPresheaf tl sq.r := hA.set tl sq.r
  let hpath : Path P.toDepPresheaf tl_raw r' :=
    { val :=
        { val := A.toDepPresheaf.castObj (by
            change CubicalSet.restrict (CubeHom.weaken2 n) γ =
              CubicalSet.restrict (CubeHom.weaken (n + 1))
                (CubicalSet.restrict (CubeHom.weaken n)
                  (CubicalSet.restrict (CubeHom.inst1 n)
                    (CubicalSet.restrict (CubeHom.weaken n) γ)))
            rw [← CubicalSet.restrict_comp (CubeHom.inst1 n), CubeHom.inst_comp_weaken,
              CubicalSet.restrict_id, ← CubicalSet.restrict_comp, ← CubeHom.weaken2_eq]) p2.val
          at0 := by
            refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 1)) _ _) ?_
            refine HEq.trans (A.subst_heq (CubeHom.faceU_eq_inst0 n).symm rfl HEq.rfl) ?_
            refine HEq.trans p2.atU ?_
            rw [Path.refl_val]
            refine HEq.symm (A.subst_heq rfl (congrArg Sigma.fst (restrict_inst1_pairLine sq))
              sq.u.at1)
          at1 := by
            refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 1)) _ _) ?_
            refine HEq.trans (A.subst_heq (CubeHom.faceD_eq_inst1 n).symm rfl HEq.rfl) ?_
            refine HEq.trans p2.atD ?_
            rw [Path.refl_val]
            refine HEq.symm (A.subst_heq rfl (congrArg Sigma.fst (restrict_inst1_pairLine sq))
              sq.d.at1) }
      at0 := by
        have hγ' : CubicalSet.restrict (Γ := pairCtx A.toDepPresheaf) (CubeHom.inst0 n)
            (CubicalSet.restrict (CubeHom.weaken n) (CubicalSet.restrict (CubeHom.inst1 n) δ)) =
            CubicalSet.restrict (CubeHom.inst1 n) δ := by
          rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
        refine Path.heq_of_val_heq hγ'
          (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y),
                (pairCtxTm0 A.toDepPresheaf).app x ≍ (pairCtxTm0 A.toDepPresheaf).app y := by
                rintro _ _ rfl; exact HEq.rfl
              exact hc hγ')
          (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y),
                (pairCtxTm1 A.toDepPresheaf).app x ≍ (pairCtxTm1 A.toDepPresheaf).app y := by
                rintro _ _ rfl; exact HEq.rfl
              exact hc hγ') ?_
        refine HEq.trans (Path.subst_val_heq (CubeHom.inst0 n) _) ?_
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.inst0 n)) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceL_eq_lift_inst0 n).symm rfl HEq.rfl) ?_
        refine HEq.trans p2.atL ?_
        have hcast_val : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y)
            (q : P.obj x), (P.toDepPresheaf.castObj h q).val ≍ q.val := by
          rintro _ _ rfl q
          rw [eq_of_heq (P.toDepPresheaf.castObj_heq rfl q)]
        exact hcast_val (restrict_inst1_pairLine sq) tl_raw
      at1 := by
        have hγ' : CubicalSet.restrict (Γ := pairCtx A.toDepPresheaf) (CubeHom.inst1 n)
            (CubicalSet.restrict (CubeHom.weaken n) (CubicalSet.restrict (CubeHom.inst1 n) δ)) =
            CubicalSet.restrict (CubeHom.inst1 n) δ := by
          rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
        refine Path.heq_of_val_heq hγ'
          (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y),
                (pairCtxTm0 A.toDepPresheaf).app x ≍ (pairCtxTm0 A.toDepPresheaf).app y := by
                rintro _ _ rfl; exact HEq.rfl
              exact hc hγ')
          (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y),
                (pairCtxTm1 A.toDepPresheaf).app x ≍ (pairCtxTm1 A.toDepPresheaf).app y := by
                rintro _ _ rfl; exact HEq.rfl
              exact hc hγ') ?_
        refine HEq.trans (Path.subst_val_heq (CubeHom.inst1 n) _) ?_
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.inst1 n)) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceR_eq_lift_inst1 n).symm rfl HEq.rfl) ?_
        refine HEq.trans p2.atR ?_
        have hcast_val : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y)
            (q : P.obj x), (P.toDepPresheaf.castObj h q).val ≍ q.val := by
          rintro _ _ rfl q
          rw [eq_of_heq (P.toDepPresheaf.castObj_heq rfl q)]
        exact (hcast_val (restrict_inst1_pairLine sq).symm (toPairPath A sq.r)).symm }
  P.pathToPathP δ l' r' hpath

/-- **Proposition 4.5 `(i) ⇒ (ii)`** (`paper.md` line 342):
Every Kan `IsSet` type satisfies `SqFill`, proved directly via Lemma 4.6 (`pathToPathP`) on the
line of path types `i ↦ Path A (u i) (d i)`. -/
def isSetToSqFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (hA : IsSet A.toDepPresheaf) : SqFill A.toDepPresheaf where
  fill {n γ} sq :=
    let line := isSetToSqFillLine A hA sq
    { val := A.toDepPresheaf.castObj (by
        rw [restrict_pairCtx]; dsimp only
        rw [← CubicalSet.restrict_comp, ← CubeHom.weaken2_eq]) line.val.val
      atL := by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceL n) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceL_eq_lift_inst0 n) rfl HEq.rfl) ?_
        have h0 := congrArg Path.val line.at0
        refine HEq.trans (Path.subst_val_heq (CubeHom.inst0 n) line.val).symm ?_
        refine HEq.trans (heq_of_eq h0) ?_
        have hcast_val : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y)
            (q : (pairPathKan A).obj x), ((pairPathKan A).toDepPresheaf.castObj h q).val ≍ q.val :=
          by rintro _ _ rfl q; rw [eq_of_heq ((pairPathKan A).toDepPresheaf.castObj_heq rfl q)]
        exact hcast_val _ (toPairPath A sq.l)
      atR := by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceR n) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceR_eq_lift_inst1 n) rfl HEq.rfl) ?_
        have h1 := congrArg Path.val line.at1
        refine HEq.trans (Path.subst_val_heq (CubeHom.inst1 n) line.val).symm ?_
        refine HEq.trans (heq_of_eq h1) ?_
        have hcast_val : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨n⟩)} (h : x = y)
            (q : (pairPathKan A).obj x), ((pairPathKan A).toDepPresheaf.castObj h q).val ≍ q.val :=
          by rintro _ _ rfl q; rw [eq_of_heq ((pairPathKan A).toDepPresheaf.castObj_heq rfl q)]
        exact hcast_val _ (toPairPath A sq.r)
      atU := by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceU n) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceU_eq_inst0 n) rfl HEq.rfl) ?_
        exact line.val.at0
      atD := by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceD n) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceD_eq_inst1 n) rfl HEq.rfl) ?_
        exact line.val.at1 }
  natural {m n} σ {γ} sq := by
    dsimp only
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 σ) _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    have hval_heq : ∀ {δ₁ δ₂ : (pairCtx A.toDepPresheaf).obj (op ⟨m + 1⟩)} (hδ : δ₁ = δ₂)
        {q₁ : (pairPathKan A).obj δ₁} {q₂ : (pairPathKan A).obj δ₂},
        q₁ ≍ q₂ → q₁.val ≍ q₂.val := by
      rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
    have hδ : CubicalSet.restrict (Γ := pairCtx A.toDepPresheaf) (CubeHom.lift σ)
        ⟨CubicalSet.restrict (CubeHom.weaken n) γ, (sq.u.val, sq.d.val)⟩ =
        ⟨CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ),
          ((sq.subst σ).u.val, (sq.subst σ).d.val)⟩ := by
      rw [restrict_pairCtx]
      apply Sigma.ext
      · dsimp only
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
      · have hγ' : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
            CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ) := by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
        have hpr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂)
            {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂},
            x₁ ≍ x₂ → y₁ ≍ y₂ → (x₁, y₁) ≍ (x₂, y₂) := by
          rintro _ _ rfl _ _ _ _ hx hy; cases hx; cases hy; exact HEq.rfl
        exact hpr hγ' (sq.u.subst_val_heq σ).symm (sq.d.subst_val_heq σ).symm
    have hstep1 : A.subst (CubeHom.lift2 σ) (isSetToSqFillLine A hA sq).val.val ≍
        ((pairPathKan A).subst (CubeHom.lift σ) (isSetToSqFillLine A hA sq).val).val := by
      refine HEq.symm (HEq.trans (Path.subst_val_heq (CubeHom.lift σ)
        (isSetToSqFillLine A hA sq).val) ?_)
      exact A.subst_heq (CubeHom.lift2_eq σ).symm rfl HEq.rfl
    refine HEq.symm (HEq.trans hstep1 ?_)
    dsimp only [isSetToSqFillLine]
    refine HEq.trans (hval_heq rfl ((pairPathKan A).subst_pathToPathP σ _ _ _ _)) ?_
    have hcast_val : ∀ {k : ℕ} {x y : (pairCtx A.toDepPresheaf).obj (op ⟨k⟩)} (h : x = y)
        (q : (pairPathKan A).obj x), ((pairPathKan A).toDepPresheaf.castObj h q).val ≍ q.val := by
      rintro _ _ _ rfl q
      rw [eq_of_heq ((pairPathKan A).toDepPresheaf.castObj_heq rfl q)]
    have hp2p_congr : ∀ {δ₁ δ₂ : (pairCtx A.toDepPresheaf).obj (op ⟨m + 1⟩)} (he : δ₁ = δ₂)
        {x₁ : (pairPathKan A).obj (CubicalSet.restrict (CubeHom.inst0 m) δ₁)}
        {x₂ : (pairPathKan A).obj (CubicalSet.restrict (CubeHom.inst0 m) δ₂)}
        {y₁ : (pairPathKan A).obj (CubicalSet.restrict (CubeHom.inst1 m) δ₁)}
        {y₂ : (pairPathKan A).obj (CubicalSet.restrict (CubeHom.inst1 m) δ₂)}
        (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
        {p₁ : Path (pairPathKan A).toDepPresheaf ((pairPathKan A).transport δ₁ x₁) y₁}
        {p₂ : Path (pairPathKan A).toDepPresheaf ((pairPathKan A).transport δ₂ x₂) y₂}
        (hp : p₁.val ≍ p₂.val),
        ((pairPathKan A).pathToPathP δ₁ x₁ y₁ p₁).val.val ≍
          ((pairPathKan A).pathToPathP δ₂ x₂ y₂ p₂).val.val := by
      rintro _ _ rfl _ _ _ _ hx hy p₁ p₂ hp
      cases hx; cases hy
      have : p₁ = p₂ := Path.ext (eq_of_heq hp)
      rw [this]
    refine hp2p_congr hδ ?_ ?_ ?_
    · refine Path.heq_of_val_heq (by rw [hδ])
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m⟩)} (h : x = y),
              (pairCtxTm0 A.toDepPresheaf).app x ≍ (pairCtxTm0 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ]))
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m⟩)} (h : x = y),
              (pairCtxTm1 A.toDepPresheaf).app x ≍ (pairCtxTm1 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ])) ?_
      refine HEq.trans (hcast_val _ _) ?_
      refine HEq.trans (Path.subst_val_heq σ _) ?_
      refine HEq.trans (A.subst_heq rfl (by rw [restrict_inst0_pairLine sq])
        (hcast_val _ (toPairPath A sq.l))) ?_
      refine HEq.trans (sq.l.subst_val_heq σ).symm ?_
      exact (hcast_val _ (toPairPath A (sq.subst σ).l)).symm
    · refine Path.heq_of_val_heq (by rw [hδ])
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m⟩)} (h : x = y),
              (pairCtxTm0 A.toDepPresheaf).app x ≍ (pairCtxTm0 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ]))
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m⟩)} (h : x = y),
              (pairCtxTm1 A.toDepPresheaf).app x ≍ (pairCtxTm1 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ])) ?_
      refine HEq.trans (hcast_val _ _) ?_
      refine HEq.trans (Path.subst_val_heq σ _) ?_
      refine HEq.trans (A.subst_heq rfl (by rw [restrict_inst1_pairLine sq])
        (hcast_val _ (toPairPath A sq.r))) ?_
      refine HEq.trans (sq.r.subst_val_heq σ).symm ?_
      exact (hcast_val _ (toPairPath A (sq.subst σ).r)).symm
    · refine Path.heq_of_val_heq (by rw [hδ])
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m + 1⟩)} (h : x = y),
              (pairCtxTm0 A.toDepPresheaf).app x ≍ (pairCtxTm0 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ]))
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m + 1⟩)} (h : x = y),
              (pairCtxTm1 A.toDepPresheaf).app x ≍ (pairCtxTm1 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ])) ?_
      refine HEq.trans (hcast_val _ _) ?_
      refine HEq.trans (Path.subst_val_heq (CubeHom.lift σ) _) ?_
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.lift σ)) _ _) ?_
      refine HEq.trans (A.subst_heq (CubeHom.lift2_eq σ).symm rfl HEq.rfl) ?_
      refine HEq.trans (hA.natural σ _ sq.r) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      have hset_congr : ∀ {x y : A.obj (CubicalSet.restrict σ γ)}
          {p₁ p₂ : Path A.toDepPresheaf x y} (hp : p₁.val = p₂.val)
          (q : Path A.toDepPresheaf x y),
          (hA.set p₁ q).val = (hA.set p₂ q).val := by
        intro x y p₁ p₂ hp q
        have : p₁ = p₂ := Path.ext hp
        rw [this]
      refine heq_of_eq (hset_congr ?_ (sq.r.subst σ)).symm
      apply eq_of_heq
      refine HEq.trans (Path.subst_val_heq σ _) ?_
      dsimp only [ofPairPath]
      refine HEq.trans (A.subst_heq rfl (by
        rw [restrict_inst1_pairLine sq, restrict_pairCtx]) (hcast_val _ _)) ?_
      let tl_raw := (pairPathKan A).transport
        (⟨CubicalSet.restrict (CubeHom.weaken n) γ, (sq.u.val, sq.d.val)⟩ :
          (pairCtx A.toDepPresheaf).obj (op ⟨n + 1⟩))
        ((pairPathKan A).toDepPresheaf.castObj (restrict_inst0_pairLine sq).symm
          (toPairPath A sq.l))
      refine HEq.trans (Path.subst_val_heq (A := (pairKanBase A).toDepPresheaf) σ tl_raw).symm ?_
      have htr := (pairPathKan A).subst_transport σ
        (⟨CubicalSet.restrict (CubeHom.weaken n) γ, (sq.u.val, sq.d.val)⟩ :
          (pairCtx A.toDepPresheaf).obj (op ⟨n + 1⟩))
        ((pairPathKan A).toDepPresheaf.castObj (restrict_inst0_pairLine sq).symm
          (toPairPath A sq.l))
      have htrv : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m⟩)} (h : x = y)
          {q₁ : (pairPathKan A).obj x} {q₂ : (pairPathKan A).obj y},
          q₁ ≍ q₂ → q₁.val ≍ q₂.val := by
        rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
      refine HEq.trans (htrv (by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
          CubeHom.comp_inst, CubeHom.eval_top]) htr) ?_
      refine HEq.symm (HEq.trans (hcast_val _ _) ?_)
      refine (htrv (by rw [hδ]) ?_).symm
      refine (pairPathKan A).transport_heq hδ ?_
      refine Path.heq_of_val_heq (by rw [hδ])
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m⟩)} (h : x = y),
              (pairCtxTm0 A.toDepPresheaf).app x ≍ (pairCtxTm0 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ]))
        (by have hc : ∀ {x y : (pairCtx A.toDepPresheaf).obj (op ⟨m⟩)} (h : x = y),
              (pairCtxTm1 A.toDepPresheaf).app x ≍ (pairCtxTm1 A.toDepPresheaf).app y := by
              rintro _ _ rfl; exact HEq.rfl
            exact hc (by rw [hδ])) ?_
      refine HEq.trans (hcast_val _ _) ?_
      refine HEq.trans (Path.subst_val_heq σ _) ?_
      refine HEq.trans (A.subst_heq rfl (by rw [restrict_inst0_pairLine sq])
        (hcast_val _ (toPairPath A sq.l))) ?_
      refine HEq.trans (sq.l.subst_val_heq σ).symm ?_
      exact (hcast_val _ (toPairPath A (sq.subst σ).l)).symm

/-- **Proposition 4.5** (`paper.md` line 327):
For any Kan cubical type `A`, UIP (`IsSet A`) is logically equivalent to the square-filling
property (`SqFill A`). -/
theorem isSet_iff_sqFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) :
    Nonempty (IsSet A.toDepPresheaf) ↔ Nonempty (SqFill A.toDepPresheaf) :=
  ⟨fun ⟨h⟩ ↦ ⟨isSetToSqFill A h⟩, fun ⟨h⟩ ↦ ⟨sqFillToIsSet h⟩⟩

end Papers.arxiv_2511_21209
