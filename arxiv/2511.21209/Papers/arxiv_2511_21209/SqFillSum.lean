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

public import Papers.arxiv_2511_21209.SumEncodeDecode

/-!
# Homogeneous `SqFill` for Coproduct Types: Section 4.3.3

This module formalizes Theorem 4.10 (`SqFill-Coproduct`) of `arXiv:2511.21209` using the
encode-decode equivalence without regularity from `Papers.arxiv_2511_21209.SumEncodeDecode`
and 4-sided homogeneous alignment (`KanType.hcompSquare`).

## Main results

* `Papers.arxiv_2511_21209.sqFill_sum` (**Theorem 4.10**, `SqFill-Coproduct`): if Kan types
  `A` and `B` satisfy `SqFill`, then their coproduct `A ⊎ B` satisfies `SqFill`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v w

/-! ### Private `HEq` Congruence Helpers -/

private theorem sum_inl_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : A.obj γ₁} {x₂ : A.obj γ₂} (hx : x₁ ≍ x₂) :
    (Sum.inl x₁ : (sumDep A B).obj γ₁) ≍ (Sum.inl x₂ : (sumDep A B).obj γ₂) := by
  subst hγ; cases hx; exact HEq.rfl

private theorem sum_swap_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : (sumDep A B).obj γ₁} {x₂ : (sumDep A B).obj γ₂} (hx : x₁ ≍ x₂) :
    Sum.swap x₁ ≍ Sum.swap x₂ := by
  subst hγ; cases hx; exact HEq.rfl

/-! ### Edge Alignment From `Path2` -/

/-- Turn a `Path2 A p q` (penultimate = alignment `s`, last = edge `j`) into an edge-alignment
`Path A p.val q.val` (penultimate = edge `j`, last = alignment `s`) via `swapLast`. -/
def path2ToAlignPath {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} {p q : Path A a₀ a₁} (α : Path2 A p q) :
    Path A p.val q.val where
  val := A.castObj (by
    rw [← CubicalSet.restrict_comp, CubeHom.swapLast_comp_weaken2, CubeHom.weaken2_eq,
      CubicalSet.restrict_comp]) (A.subst (CubeHom.swapLast n) α.val)
  at0 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 (n + 1)) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 (n + 1)) (CubeHom.swapLast n) α.val).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [← CubeHom.faceU_eq_inst0, CubeHom.faceU_comp_swapLast]) rfl HEq.rfl) ?_
    exact α.atL
  at1 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 (n + 1)) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 (n + 1)) (CubeHom.swapLast n) α.val).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [← CubeHom.faceD_eq_inst1, CubeHom.faceD_comp_swapLast]) rfl HEq.rfl) ?_
    exact α.atR

/-- Corner boundary of `path2ToAlignPath α` at `j = 0` is `refl a₀`. -/
theorem path2ToAlignPath_at0 {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} {p q : Path A a₀ a₁} (α : Path2 A p q) :
    A.subst (CubeHom.lift (CubeHom.inst0 n)) (path2ToAlignPath α).val ≍
      (Path.refl A a₀).val := by
  dsimp only [path2ToAlignPath]
  refine HEq.trans (A.subst_castObj_heq (CubeHom.lift (CubeHom.inst0 n)) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift (CubeHom.inst0 n))
    (CubeHom.swapLast n) α.val).symm ?_
  refine HEq.trans (A.subst_heq (by
    rw [← CubeHom.faceL_eq_lift_inst0, CubeHom.faceL_comp_swapLast]) rfl HEq.rfl) ?_
  exact α.atU

/-- Corner boundary of `path2ToAlignPath α` at `j = 1` is `refl a₁`. -/
theorem path2ToAlignPath_at1 {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} {p q : Path A a₀ a₁} (α : Path2 A p q) :
    A.subst (CubeHom.lift (CubeHom.inst1 n)) (path2ToAlignPath α).val ≍
      (Path.refl A a₁).val := by
  dsimp only [path2ToAlignPath]
  refine HEq.trans (A.subst_castObj_heq (CubeHom.lift (CubeHom.inst1 n)) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift (CubeHom.inst1 n))
    (CubeHom.swapLast n) α.val).symm ?_
  refine HEq.trans (A.subst_heq (by
    rw [← CubeHom.faceR_eq_lift_inst1, CubeHom.faceR_comp_swapLast]) rfl HEq.rfl) ?_
  exact α.atD

/-- Cube naturality of `path2ToAlignPath`. -/
theorem path2ToAlignPath_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ}
    {p₁ q₁ : Path A a₀ a₁} {p₂ q₂ : Path A (A.subst σ a₀) (A.subst σ a₁)}
    (α₁ : Path2 A p₁ q₁) (α₂ : Path2 A p₂ q₂)
    (hα : A.subst (CubeHom.lift2 σ) α₁.val ≍ α₂.val) :
    A.subst (CubeHom.lift (CubeHom.lift σ)) (path2ToAlignPath α₁).val ≍
      (path2ToAlignPath α₂).val := by
  dsimp only [path2ToAlignPath]
  refine HEq.trans (A.subst_castObj_heq (CubeHom.lift (CubeHom.lift σ)) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift (CubeHom.lift σ))
    (CubeHom.swapLast n) α₁.val).symm ?_
  refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
  have hcomm : CubeHom.lift (CubeHom.lift σ) ≫ CubeHom.swapLast n =
      CubeHom.swapLast m ≫ CubeHom.lift2 σ := by
    rw [← CubeHom.lift2_eq, CubeHom.lift2_comp_swapLast]
  refine (HEq.trans (A.subst_heq hcomm rfl HEq.rfl) ?_).symm
  refine HEq.trans (A.subst_comp (CubeHom.swapLast m) (CubeHom.lift2 σ) α₁.val) ?_
  exact A.subst_heq rfl (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift2_comp_weaken2]) hα

/-! ### Theorem 4.10: `SqFill` for Coproducts (`SqFill-Coproduct`) -/

/-- Extract an `A`-path from `sumEncode` when both endpoints are known to be `Sum.inl`. -/
private def sumEncodeInl {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {c₁ c₂ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
    {a₁ a₂ : A.obj γ} (h₁ : c₁ = Sum.inl a₁) (h₂ : c₂ = Sum.inl a₂)
    (p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) c₁ c₂) :
    Path A.toDepPresheaf a₁ a₂ :=
  (sumEncode A B (h₁ ▸ h₂ ▸ p :
    Path (sumDep A.toDepPresheaf B.toDepPresheaf) (Sum.inl a₁) (Sum.inl a₂))).down

private theorem sumDecode_sumEncodeInl {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {c₁ c₂ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ} {a₁ a₂ : A.obj γ}
    (h₁ : c₁ = Sum.inl a₁) (h₂ : c₂ = Sum.inl a₂)
    (p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) c₁ c₂) :
    (Sum.inl (sumEncodeInl A B h₁ h₂ p).val :
      (sumDep A.toDepPresheaf B.toDepPresheaf).obj (CubicalSet.restrict (CubeHom.weaken n) γ)) =
      (sumDecode (sumEncode A B p)).val := by
  subst h₁; subst h₂
  exact (sumDecode_inl_val (sumEncode A B p)).symm

private theorem subst_sumEncodeInl {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {c₁ c₂ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
    {a₁ a₂ : A.obj γ} (h₁ : c₁ = Sum.inl a₁) (h₂ : c₂ = Sum.inl a₂)
    {a₁' a₂' : A.obj (CubicalSet.restrict σ γ)}
    (h₁' : (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c₁ = Sum.inl a₁')
    (h₂' : (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c₂ = Sum.inl a₂')
    (p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) c₁ c₂) :
    ((sumEncodeInl A B h₁ h₂ p).subst σ).val ≍
      (sumEncodeInl A B h₁' h₂' (p.subst σ)).val := by
  subst h₁; subst h₂
  cases Sum.inl.inj h₁'; cases Sum.inl.inj h₂'
  exact heq_of_eq (congrArg Path.val (congrArg ULift.down (subst_sumEncode A B σ p)))

private def sumInlRu {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare (sumDep A B) γ)
    {luA : A.obj γ} (hlu : sq.lu = Sum.inl luA) : { x : A.obj γ // sq.ru = Sum.inl x } :=
  match h : sq.ru with
  | Sum.inl x => ⟨x, rfl⟩
  | Sum.inr _ => False.elim (sum_inl_ne_inr_path (hlu ▸ h ▸ sq.u))

private def sumInlLd {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare (sumDep A B) γ)
    {luA : A.obj γ} (hlu : sq.lu = Sum.inl luA) : { x : A.obj γ // sq.ld = Sum.inl x } :=
  match h : sq.ld with
  | Sum.inl x => ⟨x, rfl⟩
  | Sum.inr _ => False.elim (sum_inl_ne_inr_path (hlu ▸ h ▸ sq.l))

private def sumInlRd {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare (sumDep A B) γ)
    {luA : A.obj γ} (hlu : sq.lu = Sum.inl luA) : { x : A.obj γ // sq.rd = Sum.inl x } :=
  match h : sq.rd with
  | Sum.inl x => ⟨x, rfl⟩
  | Sum.inr _ => False.elim (sum_inl_ne_inr_path ((sumInlRu sq hlu).2 ▸ h ▸ sq.r))

/-- Encoded `A`-square extracted from a hollow square in `A ⊎ B` whose `lu` corner is `Sum.inl`. -/
private def sumInlEncodedSq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sumDep A.toDepPresheaf B.toDepPresheaf) γ)
    {luA : A.obj γ} (hlu : sq.lu = Sum.inl luA) : HomogHollowSquare A.toDepPresheaf γ where
  lu := luA
  ru := (sumInlRu sq hlu).1
  ld := (sumInlLd sq hlu).1
  rd := (sumInlRd sq hlu).1
  l := sumEncodeInl A B hlu (sumInlLd sq hlu).2 sq.l
  r := sumEncodeInl A B (sumInlRu sq hlu).2 (sumInlRd sq hlu).2 sq.r
  u := sumEncodeInl A B hlu (sumInlRu sq hlu).2 sq.u
  d := sumEncodeInl A B (sumInlLd sq hlu).2 (sumInlRd sq hlu).2 sq.d

/-- Case `sq.lu = Sum.inl _` of Theorem 4.10: encode into `A`, fill via `hA`, decode via `inl`,
and align boundaries along `sumDecodeEncode` via `hcompSquare`. -/
private def sqFillSumInl {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    (hA : SqFill A.toDepPresheaf) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sumDep A.toDepPresheaf B.toDepPresheaf) γ)
    {luA : A.obj γ} (hlu : sq.lu = Sum.inl luA) :
    FilledHomogSquare (sumDep A.toDepPresheaf B.toDepPresheaf) sq :=
  let fA : FilledHomogSquare A.toDepPresheaf (sumInlEncodedSq A B sq hlu) :=
    hA.fill (sumInlEncodedSq A B sq hlu)
  let base : (sumDep A.toDepPresheaf B.toDepPresheaf).obj
      (CubicalSet.restrict (CubeHom.weaken2 n) γ) := Sum.inl fA.val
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
  let mkSide : ∀ {γ₁ : Γ.obj (op ⟨n + 1⟩)} (hγ : γ₁ = CubicalSet.restrict (CubeHom.weaken n) γ)
      {x y : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
      {p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) x y}
      {b0 : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ₁}
      (hb0 : b0 ≍ (sumDecode (sumEncode A B p)).val),
      Path (sumDep A.toDepPresheaf B.toDepPresheaf) b0
        ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj hγ.symm p.val) :=
    fun {γ₁} hγ {_ _ p b0} hb0 ↦
      let q := path2ToAlignPath (sumDecodeEncode A B p)
      { val := (sumDep A.toDepPresheaf B.toDepPresheaf).castObj (by rw [hγ]) q.val
        at0 := HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
          (HEq.trans q.at0 hb0.symm)
        at1 := HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
          (HEq.trans q.at1 ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _).symm) }
  let pl := mkSide hγL (p := sq.l) (b0 := (sumDep A.toDepPresheaf B.toDepPresheaf).subst
    (CubeHom.faceL n) base) (HEq.trans (sum_inl_heq hγL fA.atL)
      (heq_of_eq (sumDecode_sumEncodeInl A B hlu (sumInlLd sq hlu).2 sq.l)))
  let pr := mkSide hγR (p := sq.r) (b0 := (sumDep A.toDepPresheaf B.toDepPresheaf).subst
    (CubeHom.faceR n) base) (HEq.trans (sum_inl_heq hγR fA.atR)
      (heq_of_eq (sumDecode_sumEncodeInl A B (sumInlRu sq hlu).2 (sumInlRd sq hlu).2 sq.r)))
  let pu := mkSide hγU (p := sq.u) (b0 := (sumDep A.toDepPresheaf B.toDepPresheaf).subst
    (CubeHom.faceU n) base) (HEq.trans (sum_inl_heq hγU fA.atU)
      (heq_of_eq (sumDecode_sumEncodeInl A B hlu (sumInlRu sq hlu).2 sq.u)))
  let pd := mkSide hγD (p := sq.d) (b0 := (sumDep A.toDepPresheaf B.toDepPresheaf).subst
    (CubeHom.faceD n) base) (HEq.trans (sum_inl_heq hγD fA.atD)
      (heq_of_eq (sumDecode_sumEncodeInl A B (sumInlLd sq hlu).2 (sumInlRd sq hlu).2 sq.d)))
  { val := (A.sum B).hcompSquare base pl pr pu pd
      (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
        (HEq.trans (path2ToAlignPath_at0 (sumDecodeEncode A B sq.l))
          (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
            (path2ToAlignPath_at0 (sumDecodeEncode A B sq.u))).symm))
      (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
        (HEq.trans (path2ToAlignPath_at0 (sumDecodeEncode A B sq.r))
          (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
            (path2ToAlignPath_at1 (sumDecodeEncode A B sq.u))).symm))
      (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
        (HEq.trans (path2ToAlignPath_at1 (sumDecodeEncode A B sq.l))
          (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
            (path2ToAlignPath_at0 (sumDecodeEncode A B sq.d))).symm))
      (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
        (HEq.trans (path2ToAlignPath_at1 (sumDecodeEncode A B sq.r))
          (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _)
            (path2ToAlignPath_at1 (sumDecodeEncode A B sq.d))).symm))
    atL := HEq.trans (heq_of_eq ((A.sum B).hcompSquare_atL base pl pr pu pd _ _ _ _))
      ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _)
    atR := HEq.trans (heq_of_eq ((A.sum B).hcompSquare_atR base pl pr pu pd _ _ _ _))
      ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _)
    atU := HEq.trans (heq_of_eq ((A.sum B).hcompSquare_atU base pl pr pu pd _ _ _ _))
      ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _)
    atD := HEq.trans (heq_of_eq ((A.sum B).hcompSquare_atD base pl pr pu pd _ _ _ _))
      ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _) }

private theorem sqFillSumInl_subst {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) (hA : SqFill A.toDepPresheaf) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sumDep A.toDepPresheaf B.toDepPresheaf) γ)
    {luA : A.obj γ} (hlu : sq.lu = Sum.inl luA)
    {luA' : A.obj (CubicalSet.restrict σ γ)} (hlu' : (sq.subst σ).lu = Sum.inl luA') :
    (sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift2 σ)
        (sqFillSumInl A B hA sq hlu).val ≍
      (sqFillSumInl A B hA (sq.subst σ) hlu').val := by
  dsimp only [sqFillSumInl]
  have hγ : CubicalSet.restrict (CubeHom.lift2 σ) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
      CubicalSet.restrict (CubeHom.weaken2 m) (CubicalSet.restrict σ γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift2_comp_weaken2]
  have hlu_eq : A.subst σ luA = luA' := by
    have h1 : (sq.subst σ).lu = Sum.inl (A.subst σ luA) := by
      rw [HomogHollowSquare.subst_lu, hlu]; rfl
    exact Sum.inl.inj (h1.symm.trans hlu')
  have hbase : (sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift2 σ)
      (Sum.inl (hA.fill (sumInlEncodedSq A B sq hlu)).val :
        (sumDep A.toDepPresheaf B.toDepPresheaf).obj (CubicalSet.restrict (CubeHom.weaken2 n) γ)) ≍
      (Sum.inl (hA.fill (sumInlEncodedSq A B (sq.subst σ) hlu')).val :
        (sumDep A.toDepPresheaf B.toDepPresheaf).obj
          (CubicalSet.restrict (CubeHom.weaken2 m) (CubicalSet.restrict σ γ))) := by
    refine sum_inl_heq hγ (HEq.trans (hA.natural σ (sumInlEncodedSq A B sq hlu))
      (hA.fill_heq rfl ?_))
    have hcorner : ∀ {c : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
        {a : A.obj γ} (h : c = Sum.inl a)
        {a' : A.obj (CubicalSet.restrict σ γ)}
        (h' : (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c = Sum.inl a'),
        A.subst σ a ≍ a' := by
      rintro _ _ rfl _ h'; exact heq_of_eq (Sum.inl.inj h')
    refine HomogHollowSquare.heq_of_fields rfl
      (heq_of_eq hlu_eq)
      (hcorner (sumInlRu sq hlu).2 (sumInlRu (sq.subst σ) hlu').2)
      (hcorner (sumInlLd sq hlu).2 (sumInlLd (sq.subst σ) hlu').2)
      (hcorner (sumInlRd sq hlu).2 (sumInlRd (sq.subst σ) hlu').2)
      (subst_sumEncodeInl A B σ hlu (sumInlLd sq hlu).2 hlu' (sumInlLd (sq.subst σ) hlu').2 sq.l)
      (subst_sumEncodeInl A B σ (sumInlRu sq hlu).2 (sumInlRd sq hlu).2
        (sumInlRu (sq.subst σ) hlu').2 (sumInlRd (sq.subst σ) hlu').2 sq.r)
      (subst_sumEncodeInl A B σ hlu (sumInlRu sq hlu).2 hlu' (sumInlRu (sq.subst σ) hlu').2 sq.u)
      (subst_sumEncodeInl A B σ (sumInlLd sq hlu).2 (sumInlRd sq hlu).2
        (sumInlLd (sq.subst σ) hlu').2 (sumInlRd (sq.subst σ) hlu').2 sq.d)
  refine (A.sum B).subst_hcompSquare σ hγ hbase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _) ?_
    refine HEq.symm (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _) ?_)
    exact (path2ToAlignPath_subst σ _ _ (subst_sumDecodeEncode A B σ sq.l)).symm
  · refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _) ?_
    refine HEq.symm (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _) ?_)
    exact (path2ToAlignPath_subst σ _ _ (subst_sumDecodeEncode A B σ sq.r)).symm
  · refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _) ?_
    refine HEq.symm (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _) ?_)
    exact (path2ToAlignPath_subst σ _ _ (subst_sumDecodeEncode A B σ sq.u)).symm
  · refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq _ _ _) ?_
    refine HEq.symm (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _) ?_)
    exact (path2ToAlignPath_subst σ _ _ (subst_sumDecodeEncode A B σ sq.d)).symm

private def swapSumPath {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {x y : (sumDep A B).obj γ} (p : Path (sumDep A B) x y) :
    Path (sumDep B A) (Sum.swap x) (Sum.swap y) where
  val := Sum.swap p.val
  at0 := by
    have hsw : (sumDep B A).subst (CubeHom.inst0 n) (Sum.swap p.val) =
        Sum.swap ((sumDep A B).subst (CubeHom.inst0 n) p.val) := by cases p.val <;> rfl
    rw [hsw]
    exact sum_swap_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at0
  at1 := by
    have hsw : (sumDep B A).subst (CubeHom.inst1 n) (Sum.swap p.val) =
        Sum.swap ((sumDep A B).subst (CubeHom.inst1 n) p.val) := by cases p.val <;> rfl
    rw [hsw]
    exact sum_swap_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at1

private theorem swapSumPath_subst_val {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {x y : (sumDep A B).obj γ} (p : Path (sumDep A B) x y) :
    ((swapSumPath p).subst σ).val ≍ (swapSumPath (p.subst σ)).val := by
  refine HEq.trans ((swapSumPath p).subst_val_heq σ) ?_
  have hsw : (sumDep B A).subst (CubeHom.lift σ) (Sum.swap p.val) =
      Sum.swap ((sumDep A B).subst (CubeHom.lift σ) p.val) := by cases p.val <;> rfl
  dsimp only [swapSumPath]
  rw [hsw]
  exact sum_swap_heq (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
    (p.subst_val_heq σ).symm

private def swapSumSquare {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sumDep A B) γ) : HomogHollowSquare (sumDep B A) γ where
  lu := Sum.swap sq.lu
  ru := Sum.swap sq.ru
  ld := Sum.swap sq.ld
  rd := Sum.swap sq.rd
  l := swapSumPath sq.l
  r := swapSumPath sq.r
  u := swapSumPath sq.u
  d := swapSumPath sq.d

private theorem swapSumSquare_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare (sumDep A B) γ) :
    (swapSumSquare sq).subst σ = swapSumSquare (sq.subst σ) := by
  apply eq_of_heq
  have hsw : ∀ (x : (sumDep A B).obj γ),
      (sumDep B A).subst σ (Sum.swap x) = Sum.swap ((sumDep A B).subst σ x) := fun x ↦ by
    cases x <;> rfl
  refine HomogHollowSquare.heq_of_fields rfl
    (heq_of_eq (hsw sq.lu)) (heq_of_eq (hsw sq.ru))
    (heq_of_eq (hsw sq.ld)) (heq_of_eq (hsw sq.rd))
    (swapSumPath_subst_val σ sq.l) (swapSumPath_subst_val σ sq.r)
    (swapSumPath_subst_val σ sq.u) (swapSumPath_subst_val σ sq.d)

private def unswapFilledSum {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {sq : HomogHollowSquare (sumDep A B) γ}
    (f : FilledHomogSquare (sumDep B A) (swapSumSquare sq)) :
    FilledHomogSquare (sumDep A B) sq where
  val := Sum.swap f.val
  atL := by
    have hf : (sumDep A B).subst (CubeHom.faceL n) (Sum.swap f.val) =
        Sum.swap ((sumDep B A).subst (CubeHom.faceL n) f.val) := by cases f.val <;> rfl
    rw [hf]
    refine HEq.trans (sum_swap_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceL_comp_weaken2]) f.atL) ?_
    exact heq_of_eq (Sum.swap_swap (sq.l.val : A.obj _ ⊕ B.obj _))
  atR := by
    have hf : (sumDep A B).subst (CubeHom.faceR n) (Sum.swap f.val) =
        Sum.swap ((sumDep B A).subst (CubeHom.faceR n) f.val) := by cases f.val <;> rfl
    rw [hf]
    refine HEq.trans (sum_swap_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceR_comp_weaken2]) f.atR) ?_
    exact heq_of_eq (Sum.swap_swap (sq.r.val : A.obj _ ⊕ B.obj _))
  atU := by
    have hf : (sumDep A B).subst (CubeHom.faceU n) (Sum.swap f.val) =
        Sum.swap ((sumDep B A).subst (CubeHom.faceU n) f.val) := by cases f.val <;> rfl
    rw [hf]
    refine HEq.trans (sum_swap_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceU_comp_weaken2]) f.atU) ?_
    exact heq_of_eq (Sum.swap_swap (sq.u.val : A.obj _ ⊕ B.obj _))
  atD := by
    have hf : (sumDep A B).subst (CubeHom.faceD n) (Sum.swap f.val) =
        Sum.swap ((sumDep B A).subst (CubeHom.faceD n) f.val) := by cases f.val <;> rfl
    rw [hf]
    refine HEq.trans (sum_swap_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.faceD_comp_weaken2]) f.atD) ?_
    exact heq_of_eq (Sum.swap_swap (sq.d.val : A.obj _ ⊕ B.obj _))

/-- **Theorem 4.10** (`SqFill-Coproduct`, `paper.md` line 470):
If Kan cubical types `A` and `B` satisfy `SqFill`, then their coproduct `A ⊎ B` satisfies
`SqFill`, proved via the encode-decode method without regularity. -/
def sqFill_sum {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    (hA : SqFill A.toDepPresheaf) (hB : SqFill B.toDepPresheaf) :
    SqFill (sumDep A.toDepPresheaf B.toDepPresheaf) where
  fill {n γ} sq :=
    match h : sq.lu with
    | Sum.inl _ => sqFillSumInl A B hA sq h
    | Sum.inr _ =>
      unswapFilledSum (sqFillSumInl B A hB (swapSumSquare sq) (by
        dsimp only [swapSumSquare]; rw [h]; rfl))
  natural {m n} σ {γ} sq := by
    have hγ : CubicalSet.restrict (CubeHom.lift2 σ) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
        CubicalSet.restrict (CubeHom.weaken2 m) (CubicalSet.restrict σ γ) := by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift2_comp_weaken2]
    split
    · rename_i a₁ h₁
      have h' : (sq.subst σ).lu = Sum.inl (A.subst σ a₁) := by
        rw [HomogHollowSquare.subst_lu, h₁]; rfl
      split
      · rename_i a₂ h₂
        exact sqFillSumInl_subst A B hA σ sq h₁ h₂
      · rename_i b₂ h₂
        exact absurd (h'.symm.trans h₂) (by simp)
    · rename_i b₁ h₁
      have h' : (sq.subst σ).lu = Sum.inr (B.subst σ b₁) := by
        rw [HomogHollowSquare.subst_lu, h₁]; rfl
      split
      · rename_i a₂ h₂
        exact absurd (h'.symm.trans h₂) (by simp)
      · rename_i b₂ h₂
        dsimp only [unswapFilledSum]
        have hsw_sub : ∀ (x : (sumDep B.toDepPresheaf A.toDepPresheaf).obj
            (CubicalSet.restrict (CubeHom.weaken2 n) γ)),
            (sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift2 σ) (Sum.swap x) =
              Sum.swap ((sumDep B.toDepPresheaf A.toDepPresheaf).subst (CubeHom.lift2 σ) x) :=
          fun x ↦ by cases x <;> rfl
        rw [hsw_sub]
        refine sum_swap_heq hγ ?_
        have hnat := sqFillSumInl_subst B A hB σ (swapSumSquare sq)
          (luA := b₁) (by dsimp only [swapSumSquare]; rw [h₁]; rfl)
          (luA' := B.subst σ b₁) (by
            rw [swapSumSquare_subst]; dsimp only [swapSumSquare]; rw [h']; rfl)
        refine HEq.trans hnat ?_
        have hcongr : ∀ {sq₁ sq₂ : HomogHollowSquare (sumDep B.toDepPresheaf A.toDepPresheaf)
            (CubicalSet.restrict σ γ)} (hsq : sq₁ = sq₂)
            {x₁ x₂ : B.obj (CubicalSet.restrict σ γ)}
            (hx₁ : sq₁.lu = Sum.inl x₁) (hx₂ : sq₂.lu = Sum.inl x₂),
            (sqFillSumInl B A hB sq₁ hx₁).val = (sqFillSumInl B A hB sq₂ hx₂).val := by
          rintro _ _ rfl _ _ hx₁ hx₂
          cases Sum.inl.inj (hx₁.symm.trans hx₂)
          rfl
        exact heq_of_eq (hcongr (swapSumSquare_subst σ sq) _ _)

end Papers.arxiv_2511_21209
