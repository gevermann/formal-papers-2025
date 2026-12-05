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

public import Papers.arxiv_2511_21209.SqFill

/-!
# Homogeneous `SqFill` for Path Types: Section 4.3.4

This module formalizes Theorem 4.11 (`SqFill-Path`) of `arXiv:2511.21209`: if a Kan cubical
type `A` satisfies `SqFill`, then for any semantic endpoints `a₀ a₁ : DepPresheaf.Tm A`, the path
type `Path A a₀ a₁` satisfies `SqFill`.

## Main results

* `Papers.arxiv_2511_21209.sqFill_path` (**Theorem 4.11**, `SqFill-Path`): if `A` satisfies
  `SqFill`, then `pathDep A a₀ a₁` satisfies `SqFill`, proved via a constant `lu` bottom square
  and a single `hcompSquare` aligning the four sides via `IsSet A` (Proposition 4.5).
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v

/-! ### Theorem 4.11: `SqFill` for Path Types (`SqFill-Path`) -/

/-- Convert a 2-path `α : Path2 A p q` between paths `p q : Path A (a₀ γ) (a₁ γ)` into a path
in `pathDep A a₀ a₁`. -/
private def path2ToPathOfPath {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (a₀ a₁ : DepPresheaf.Tm A) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {p q : Path A (a₀.app γ) (a₁.app γ)} (α : Path2 A p q) :
    Path (pathDep A a₀ a₁) p q where
  val :=
    { val := A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.weaken2_eq]) α.val
      at0 := by
        refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 (n + 1)) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceU_eq_inst0 n).symm rfl HEq.rfl) ?_
        refine HEq.trans α.atU ?_
        rw [Path.refl_val, a₀.natural (CubeHom.weaken n) γ]
      at1 := by
        refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 (n + 1)) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceD_eq_inst1 n).symm rfl HEq.rfl) ?_
        refine HEq.trans α.atD ?_
        rw [Path.refl_val, a₁.natural (CubeHom.weaken n) γ] }
  at0 := by
    have hγ : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    refine Path.heq_of_val_heq hγ
      (by
        have hc : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hc hγ)
      (by
        have hc : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hc hγ) ?_
    refine HEq.trans (Path.subst_val_heq (CubeHom.inst0 n) _) ?_
    refine HEq.trans (A.subst_castObj_heq (CubeHom.lift (CubeHom.inst0 n)) _ _) ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceL_eq_lift_inst0 n).symm rfl HEq.rfl) α.atL
  at1 := by
    have hγ : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    refine Path.heq_of_val_heq hγ
      (by
        have hc : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hc hγ)
      (by
        have hc : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hc hγ) ?_
    refine HEq.trans (Path.subst_val_heq (CubeHom.inst1 n) _) ?_
    refine HEq.trans (A.subst_castObj_heq (CubeHom.lift (CubeHom.inst1 n)) _ _) ?_
    exact HEq.trans (A.subst_heq (CubeHom.faceR_eq_lift_inst1 n).symm rfl HEq.rfl) α.atR

private theorem path2ToPathOfPath_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (a₀ a₁ : DepPresheaf.Tm A) {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ₁ : Γ.obj (op ⟨n⟩)} {γ₂ : Γ.obj (op ⟨m⟩)} (hγ : CubicalSet.restrict σ γ₁ = γ₂)
    {p₁ q₁ : Path A (a₀.app γ₁) (a₁.app γ₁)} {p₂ q₂ : Path A (a₀.app γ₂) (a₁.app γ₂)}
    (α₁ : Path2 A p₁ q₁) (α₂ : Path2 A p₂ q₂)
    (hα : A.subst (CubeHom.lift2 σ) α₁.val ≍ α₂.val) :
    (pathDep A a₀ a₁).subst (CubeHom.lift σ) (path2ToPathOfPath a₀ a₁ α₁).val ≍
      (path2ToPathOfPath a₀ a₁ α₂).val := by
  have hγw : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ₁) =
      CubicalSet.restrict (CubeHom.weaken m) γ₂ := by
    rw [← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken, CubicalSet.restrict_comp, hγ]
  refine Path.heq_of_val_heq hγw
    (by
      have hc : ∀ {x y : Γ.obj (op ⟨m + 1⟩)} (h : x = y), a₀.app x ≍ a₀.app y := by
        rintro _ _ rfl; exact HEq.rfl
      exact hc hγw)
    (by
      have hc : ∀ {x y : Γ.obj (op ⟨m + 1⟩)} (h : x = y), a₁.app x ≍ a₁.app y := by
        rintro _ _ rfl; exact HEq.rfl
      exact hc hγw) ?_
  refine HEq.trans (Path.subst_val_heq (CubeHom.lift σ) _) ?_
  dsimp only [path2ToPathOfPath]
  refine HEq.trans (A.subst_castObj_heq (CubeHom.lift (CubeHom.lift σ)) _ _) ?_
  refine HEq.trans (A.subst_heq (CubeHom.lift2_eq σ).symm rfl HEq.rfl) ?_
  exact HEq.trans hα (A.castObj_heq _ _).symm

/-- Congruence for `hSet.set` when contexts and paths are heterogeneously equal. -/
private theorem isSet_set_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} (hSet : IsSet A)
    {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂} (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {p₁ q₁ : Path A x₁ y₁} {p₂ q₂ : Path A x₂ y₂}
    (hp : p₁ ≍ p₂) (hq : q₁ ≍ q₂) :
    (hSet.set p₁ q₁).val ≍ (hSet.set p₂ q₂).val := by
  subst hγ; cases hx; cases hy; cases hp; cases hq; exact HEq.rfl

/-- **Theorem 4.11** (`SqFill-Path`, `paper.md` line 525):
If a Kan cubical type `A` satisfies `SqFill`, then for any semantic terms `a₀ a₁ : Tm A`,
the path type `Path A a₀ a₁` satisfies `SqFill` via a constant `lu` base square and a single
`hcompSquare` along the `IsSet` side faces (derived via Proposition 4.5). -/
def sqFill_path {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (hA : SqFill A.toDepPresheaf)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) :
    SqFill (pathDep A.toDepPresheaf a₀ a₁) :=
  let hSet : IsSet A.toDepPresheaf := sqFillToIsSet hA
  let P := A.pathType a₀ a₁
  let hside_nat : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
      {γ₁ : Γ.obj (op ⟨n⟩)} {γ₂ : Γ.obj (op ⟨m⟩)} (hγ : CubicalSet.restrict σ γ₁ = γ₂)
      {p₁ q₁ : Path A.toDepPresheaf (a₀.app γ₁) (a₁.app γ₁)}
      {p₂ q₂ : Path A.toDepPresheaf (a₀.app γ₂) (a₁.app γ₂)}
      (hp : P.subst σ p₁ ≍ p₂) (hq : P.subst σ q₁ ≍ q₂),
      P.subst (CubeHom.lift σ) (path2ToPathOfPath a₀ a₁ (hSet.set p₁ q₁)).val ≍
        (path2ToPathOfPath a₀ a₁ (hSet.set p₂ q₂)).val :=
    fun {m n} σ {γ₁ γ₂} hγ {p₁ q₁ p₂ q₂} hp hq ↦
      path2ToPathOfPath_subst a₀ a₁ σ hγ (hSet.set p₁ q₁) (hSet.set p₂ q₂)
        (HEq.trans (hSet.natural σ p₁ q₁)
          (isSet_set_heq hSet hγ
            (by
              rw [a₀.natural σ γ₁]
              have hc : ∀ {x y : Γ.obj (op ⟨m⟩)} (h : x = y), a₀.app x ≍ a₀.app y := by
                rintro _ _ rfl; exact HEq.rfl
              exact hc hγ)
            (by
              rw [a₁.natural σ γ₁]
              have hc : ∀ {x y : Γ.obj (op ⟨m⟩)} (h : x = y), a₁.app x ≍ a₁.app y := by
                rintro _ _ rfl; exact HEq.rfl
              exact hc hγ)
            (HEq.trans (Path.heq_of_val_heq (p₁ := p₁.subst σ) (p₂ := P.subst σ p₁) rfl
              (heq_of_eq (a₀.natural σ γ₁)) (heq_of_eq (a₁.natural σ γ₁)) HEq.rfl) hp)
            (HEq.trans (Path.heq_of_val_heq (p₁ := q₁.subst σ) (p₂ := P.subst σ q₁) rfl
              (heq_of_eq (a₀.natural σ γ₁)) (heq_of_eq (a₁.natural σ γ₁)) HEq.rfl) hq)))
  { fill := fun {n γ} sq ↦
      let base : P.obj (CubicalSet.restrict (CubeHom.weaken2 n) γ) :=
        P.subst (CubeHom.weaken2 n) sq.lu
      let hγL : CubicalSet.restrict (CubeHom.faceL n) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
          CubicalSet.restrict (CubeHom.weaken n) γ := by
        rw [← CubicalSet.restrict_comp, CubeHom.faceL_comp_weaken2]
      let hγR : CubicalSet.restrict (CubeHom.faceR n) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
          CubicalSet.restrict (CubeHom.weaken n) γ := by
        rw [← CubicalSet.restrict_comp, CubeHom.faceR_comp_weaken2]
      let hγU : CubicalSet.restrict (CubeHom.faceU n) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
          CubicalSet.restrict (CubeHom.weaken n) γ := by
        rw [← CubicalSet.restrict_comp, CubeHom.faceU_comp_weaken2]
      let hγD : CubicalSet.restrict (CubeHom.faceD n) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
          CubicalSet.restrict (CubeHom.weaken n) γ := by
        rw [← CubicalSet.restrict_comp, CubeHom.faceD_comp_weaken2]
      let bL := P.toDepPresheaf.castObj hγL.symm sq.l.val
      let bR := P.toDepPresheaf.castObj hγR.symm sq.r.val
      let bU := P.toDepPresheaf.castObj hγU.symm sq.u.val
      let bD := P.toDepPresheaf.castObj hγD.symm sq.d.val
      let pl := path2ToPathOfPath a₀ a₁ (hSet.set (P.subst (CubeHom.faceL n) base) bL)
      let pr := path2ToPathOfPath a₀ a₁ (hSet.set (P.subst (CubeHom.faceR n) base) bR)
      let pu := path2ToPathOfPath a₀ a₁ (hSet.set (P.subst (CubeHom.faceU n) base) bU)
      let pd := path2ToPathOfPath a₀ a₁ (hSet.set (P.subst (CubeHom.faceD n) base) bD)
      let hbase_c : ∀ (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
          (e : CubeCat.mk n ⟶ CubeCat.mk (n + 1))
          (hfe : (e ≫ f) ≫ CubeHom.weaken2 n = 𝟙 (CubeCat.mk n)),
          P.subst e (P.subst f base) ≍ sq.lu := fun f e hfe ↦
        HEq.trans (P.subst_comp e f base).symm
          (HEq.trans (P.subst_comp (e ≫ f) (CubeHom.weaken2 n) sq.lu).symm
            (HEq.trans (P.subst_heq hfe rfl HEq.rfl) (P.subst_id sq.lu)))
      let hctx_c : ∀ (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
          (e : CubeCat.mk n ⟶ CubeCat.mk (n + 1))
          (hfe : (e ≫ f) ≫ CubeHom.weaken2 n = 𝟙 (CubeCat.mk n)),
          CubicalSet.restrict e
            (CubicalSet.restrict f (CubicalSet.restrict (CubeHom.weaken2 n) γ)) = γ := fun f e hfe ↦
        by rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, hfe, CubicalSet.restrict_id]
      { val := P.hcompSquare base pl pr pu pd
          (HEq.trans
            (hside_nat (CubeHom.inst0 n)
              (hctx_c (CubeHom.faceL n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceL, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceL n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceL, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) sq.l.at0))
            (hside_nat (CubeHom.inst0 n)
              (hctx_c (CubeHom.faceU n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceU, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceU n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceU, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _)
                sq.u.at0)).symm)
          (HEq.trans
            (hside_nat (CubeHom.inst0 n)
              (hctx_c (CubeHom.faceR n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceR, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceR n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceR, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) sq.r.at0))
            (hside_nat (CubeHom.inst1 n)
              (hctx_c (CubeHom.faceU n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceU, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceU n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceU, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _)
                sq.u.at1)).symm)
          (HEq.trans
            (hside_nat (CubeHom.inst1 n)
              (hctx_c (CubeHom.faceL n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceL, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceL n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceL, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) sq.l.at1))
            (hside_nat (CubeHom.inst0 n)
              (hctx_c (CubeHom.faceD n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceD, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceD n) (CubeHom.inst0 n)
                (by rw [CubeHom.inst0_comp_faceD, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _)
                sq.d.at0)).symm)
          (HEq.trans
            (hside_nat (CubeHom.inst1 n)
              (hctx_c (CubeHom.faceR n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceR, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceR n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceR, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) sq.r.at1))
            (hside_nat (CubeHom.inst1 n)
              (hctx_c (CubeHom.faceD n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceD, CubeHom.inst2_comp_weaken2]))
              (hbase_c (CubeHom.faceD n) (CubeHom.inst1 n)
                (by rw [CubeHom.inst1_comp_faceD, CubeHom.inst2_comp_weaken2]))
              (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _)
                sq.d.at1)).symm)
        atL := HEq.trans (heq_of_eq (P.hcompSquare_atL base pl pr pu pd _ _ _ _))
          (P.toDepPresheaf.castObj_heq _ _)
        atR := HEq.trans (heq_of_eq (P.hcompSquare_atR base pl pr pu pd _ _ _ _))
          (P.toDepPresheaf.castObj_heq _ _)
        atU := HEq.trans (heq_of_eq (P.hcompSquare_atU base pl pr pu pd _ _ _ _))
          (P.toDepPresheaf.castObj_heq _ _)
        atD := HEq.trans (heq_of_eq (P.hcompSquare_atD base pl pr pu pd _ _ _ _))
          (P.toDepPresheaf.castObj_heq _ _) }
    natural := fun {m n} σ {γ} sq ↦ by
      dsimp only
      have hγ : CubicalSet.restrict (CubeHom.lift2 σ) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
          CubicalSet.restrict (CubeHom.weaken2 m) (CubicalSet.restrict σ γ) := by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift2_comp_weaken2]
      have hbase : P.subst (CubeHom.lift2 σ) (P.subst (CubeHom.weaken2 n) sq.lu) ≍
          P.subst (CubeHom.weaken2 m) (P.subst σ sq.lu) :=
        HEq.trans (P.subst_comp (CubeHom.lift2 σ) (CubeHom.weaken2 n) sq.lu).symm
          (HEq.trans (P.subst_heq (CubeHom.lift2_comp_weaken2 σ) rfl HEq.rfl)
            (P.subst_comp (CubeHom.weaken2 m) σ sq.lu))
      have hbase_f : ∀ (fn : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
          (fm : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2))
          (hcomm : CubeHom.lift σ ≫ fn = fm ≫ CubeHom.lift2 σ),
          P.subst (CubeHom.lift σ) (P.subst fn (P.subst (CubeHom.weaken2 n) sq.lu)) ≍
            P.subst fm (P.subst (CubeHom.weaken2 m) (P.subst σ sq.lu)) := fun fn fm hcomm ↦
        HEq.trans (P.subst_comp (CubeHom.lift σ) fn _).symm
          (HEq.trans (P.subst_heq hcomm rfl HEq.rfl)
            (HEq.trans (P.subst_comp fm (CubeHom.lift2 σ) _) (P.subst_heq rfl hγ hbase)))
      exact P.subst_hcompSquare σ hγ hbase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hside_nat (CubeHom.lift σ) (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceL_comp_lift2,
              CubicalSet.restrict_comp, hγ])
          (hbase_f (CubeHom.faceL n) (CubeHom.faceL m) (CubeHom.faceL_comp_lift2 σ).symm)
          (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.l.subst_val_heq σ).symm (P.toDepPresheaf.castObj_heq _ _).symm)))
        (hside_nat (CubeHom.lift σ) (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceR_comp_lift2,
              CubicalSet.restrict_comp, hγ])
          (hbase_f (CubeHom.faceR n) (CubeHom.faceR m) (CubeHom.faceR_comp_lift2 σ).symm)
          (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.r.subst_val_heq σ).symm (P.toDepPresheaf.castObj_heq _ _).symm)))
        (hside_nat (CubeHom.lift σ) (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceU_comp_lift2,
              CubicalSet.restrict_comp, hγ])
          (hbase_f (CubeHom.faceU n) (CubeHom.faceU m) (CubeHom.faceU_comp_lift2 σ).symm)
          (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.u.subst_val_heq σ).symm (P.toDepPresheaf.castObj_heq _ _).symm)))
        (hside_nat (CubeHom.lift σ) (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceD_comp_lift2,
              CubicalSet.restrict_comp, hγ])
          (hbase_f (CubeHom.faceD n) (CubeHom.faceD m) (CubeHom.faceD_comp_lift2 σ).symm)
          (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.d.subst_val_heq σ).symm (P.toDepPresheaf.castObj_heq _ _).symm))) }

end Papers.arxiv_2511_21209
