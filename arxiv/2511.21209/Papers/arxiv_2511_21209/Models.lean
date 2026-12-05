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

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2511_21209.SqFillPi
public import Papers.arxiv_2511_21209.SqFillSigma
public import Papers.arxiv_2511_21209.SqFillSum
public import Papers.arxiv_2511_21209.SqFillPath
public import Papers.arxiv_2511_21209.SqPFillPi
public import Papers.arxiv_2511_21209.SqPFillPath

/-!
# Semantic Models and Joint Non-Vacuity Witnesses: Sections 1, 2.1, 2.3.2, and 2.5

This module constructs the semantic models discussed in Chapters 1–2 of `arXiv:2511.21209` and
instantiates all main square-filling theorems on non-degenerate intended-domain objects:

1. **Set model (Section 2.5)**: discrete Kan types (`discrete`, `depDiscrete`) satisfy `IsSet`,
   `SqFill`, `SqPFill`, and `SqPFillFamily`.
2. **Groupoid model (Section 1 & Section 2.1, Hofmann–Streicher)**: every small groupoid `G`
   induces a Kan cubical type `KanType.cubicalNerve Γ G`; for `G = SingleObj (Equiv.Perm Bool)`
   (the groupoid of `Bool` and its two automorphisms `id` and `not`, `paper.md` line 73),
   `IsSet`, `SqFill`, and `SqPFill` are uninhabited.
3. **Non-regular Kan type (Section 2.3.2, `paper.md` line 197)**: `KanType.nonRegularBool` is a
   genuine Kan cubical type whose transport along a constant line is strictly non-regular
   (`transport const a ≠ a`), while still satisfying `SqFill`, `IsSet`, and `SqPFill`.
4. **Non-degenerate composite witnesses**: joint non-vacuity instantiations of Theorems 4.7–4.8,
   4.10–4.11, and 4.13–4.16 on genuinely dependent types (`Σ n : ℕ, Fin (n + 2)`,
   `(n : ℕ) → Fin (n + 2)`), coproducts (`nonRegularBool ⊎ ℕ`), path types, and non-regular
   Kan types.

## Main definitions

* `Papers.arxiv_2511_21209.KanType.depDiscreteDep`, `KanType.depDiscrete`: dependent discrete
  Kan families over `discreteDep Γ I`.
* `Papers.arxiv_2511_21209.GroupoidCube`, `KanType.cubicalNerveDep`, `KanType.cubicalNerve`:
  cubical nerve of a groupoid as a Kan cubical type (Section 2.1).
* `Papers.arxiv_2511_21209.KanType.nonRegularBoolDep`, `KanType.nonRegularBool`: Kan cubical
  type without regularity (Section 2.3.2).

## Main results

* `Papers.arxiv_2511_21209.discrete_isSet`, `discrete_sqFill`, `discrete_sqPFill`,
  `depDiscrete_sqFill`, `depDiscrete_sqPFillFamily`: set-model consistency of UIP and
  square-filling (Section 2.5).
* `Papers.arxiv_2511_21209.not_isSet_boolAutGroupoid`, `not_sqFill_boolAutGroupoid`,
  `not_sqPFill_boolAutGroupoid`: refutation of UIP, `SqFill`, and `SqPFill` in the groupoid
  model via the two automorphisms `id ≠ not` of `Bool` (Sections 1 and 2.1).
* `Papers.arxiv_2511_21209.nonRegularBool_not_regular`, `nonRegularBool_sqFill`,
  `nonRegularBool_sqPFill`: failure of strict regularity alongside `SqFill`/`SqPFill`
  (Section 2.3.2).
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v w

/-! ### Section 2.5: Set Model (`IsSet`, `SqFill`, `SqPFill` for Discrete Types) -/

/-- Every discrete type satisfies `IsSet` (UIP) in the set model (Section 2.5). -/
def discrete_isSet (Γ : CubicalSet.{u}) (X : Type v) : IsSet (discreteDep Γ X) where
  set {n γ x y} p q :=
    { val := x
      atL := heq_of_eq (eq_of_heq p.at0).symm
      atR := heq_of_eq (eq_of_heq q.at0).symm
      atU := by rw [Path.refl_val]; exact HEq.rfl
      atD := by
        rw [Path.refl_val]
        exact heq_of_eq ((eq_of_heq p.at0).symm.trans (eq_of_heq p.at1)) }
  natural {_ _} _ {_ _ _} _ _ := HEq.rfl

/-- Every discrete type satisfies homogeneous `SqFill` (Section 2.5). -/
def discrete_sqFill (Γ : CubicalSet.{u}) (X : Type v) : SqFill (discreteDep Γ X) where
  fill sq :=
    { val := sq.lu
      atL := heq_of_eq (eq_of_heq sq.l.at0).symm
      atR := heq_of_eq (((eq_of_heq sq.u.at0).symm.trans (eq_of_heq sq.u.at1)).trans
        (eq_of_heq sq.r.at0).symm)
      atU := heq_of_eq (eq_of_heq sq.u.at0).symm
      atD := heq_of_eq (((eq_of_heq sq.l.at0).symm.trans (eq_of_heq sq.l.at1)).trans
        (eq_of_heq sq.d.at0).symm) }
  natural {_ _} _ {_} _ := HEq.rfl

/-- Every discrete square of types satisfies heterogeneous `SqPFill` (Section 2.5). -/
def discrete_sqPFill (Γ : CubicalSet.{u}) (X : Type v) : SqPFill (discreteDep Γ.timesI2 X) where
  fill sq :=
    { val := sq.lu
      atL := (eq_of_heq sq.l_at0).symm
      atR := ((eq_of_heq sq.u_at0).symm.trans (eq_of_heq sq.u_at1)).trans (eq_of_heq sq.r_at0).symm
      atU := (eq_of_heq sq.u_at0).symm
      atD := ((eq_of_heq sq.l_at0).symm.trans (eq_of_heq sq.l_at1)).trans
        (eq_of_heq sq.d_at0).symm }
  natural {_ _} σ {_} sq :=
    HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm

/-- A constant discrete family over any square `A` satisfies `SqPFillFamily`. -/
def discrete_sqPFillFamily {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ.timesI2) (X : Type w) :
    SqPFillFamily A (discreteDep A.ext X) where
  fill _ sq :=
    { val := sq.lu
      atL := (eq_of_heq sq.l_at0).symm
      atR := ((eq_of_heq sq.u_at0).symm.trans (eq_of_heq sq.u_at1)).trans (eq_of_heq sq.r_at0).symm
      atU := (eq_of_heq sq.u_at0).symm
      atD := ((eq_of_heq sq.l_at0).symm.trans (eq_of_heq sq.l_at1)).trans
        (eq_of_heq sq.d_at0).symm }
  natural {_ _} σ {_} _ sq :=
    HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm

/-- Genuinely dependent discrete presheaf `P : I → Type w` over `(discreteDep Γ I).ext`. -/
@[expose]
def KanType.depDiscreteDep (Γ : CubicalSet.{u}) {I : Type v} (P : I → Type w) :
    DepPresheaf.{max u v, w} (discreteDep Γ I).ext where
  obj p := P p.2
  subst {_ _} _ {_} x := x
  subst_id _ := HEq.rfl
  subst_comp {_ _ _} _ _ {_} _ := HEq.rfl

/-- Genuinely dependent discrete Kan family `P : I → Type w` over `(discreteDep Γ I).ext`. -/
def KanType.depDiscrete (Γ : CubicalSet.{u}) {I : Type v} (P : I → Type w) :
    KanType.{max u v, w} (discreteDep Γ I).ext where
  toDepPresheaf := depDiscreteDep Γ P
  hcomp _ _ _ a₀ _ := a₀
  hcomp_eq {n} γ φ u a₀ hagree hφ := by
    apply heq_of_eq
    have hw : CubeHom.eval (CubeHom.weaken n) φ = ⊤ := by rw [hφ, CubeHom.eval_top]
    let y : P γ.2 := u.app (CubeHom.weaken n) (FreeDeMorgan.var (Fin.last n)) hw
    have h0 : y = u.app (𝟙 (CubeCat.mk n)) ⊥ (by rw [CubeHom.eval_id, hφ]) := by
      apply eq_of_heq
      refine HEq.trans (u.natural (CubeHom.inst0 n) (CubeHom.weaken n) _ hw) ?_
      exact u.app_heq (CubeHom.inst_comp_weaken ⊥) (CubeHom.inst_eval_last ⊥) _ _
    have h1 : y = u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
      apply eq_of_heq
      refine HEq.trans (u.natural (CubeHom.inst1 n) (CubeHom.weaken n) _ hw) ?_
      exact u.app_heq (CubeHom.inst_comp_weaken ⊤) (CubeHom.inst_eval_last ⊤) _ _
    exact (hagree (𝟙 (CubeCat.mk n)) (by rw [CubeHom.eval_id, hφ])).trans (h0.symm.trans h1)
  subst_hcomp _ _ _ _ _ _ := rfl
  transp _ _ _ a₀ := a₀
  transp_eq _ _ _ _ _ := HEq.rfl
  subst_transp τ _ _ _ a₀ :=
    ((depDiscreteDep Γ P).castObj_heq _ ((depDiscreteDep Γ P).subst τ a₀)).symm

/-- Every dependent discrete family `P : I → Type w` satisfies `SqFill`. -/
def depDiscrete_sqFill (Γ : CubicalSet.{u}) {I : Type v} (P : I → Type w) :
    SqFill (depDiscreteDep Γ P) where
  fill sq :=
    { val := sq.lu
      atL := heq_of_eq (eq_of_heq sq.l.at0).symm
      atR := heq_of_eq (((eq_of_heq sq.u.at0).symm.trans (eq_of_heq sq.u.at1)).trans
        (eq_of_heq sq.r.at0).symm)
      atU := heq_of_eq (eq_of_heq sq.u.at0).symm
      atD := heq_of_eq (((eq_of_heq sq.l.at0).symm.trans (eq_of_heq sq.l.at1)).trans
        (eq_of_heq sq.d.at0).symm) }
  natural {_ _} _ {_} _ := HEq.rfl

/-- Every dependent discrete family `P : I → Type w` over `discreteDep Γ.timesI2 I` satisfies
`SqPFillFamily`. -/
def depDiscrete_sqPFillFamily (Γ : CubicalSet.{u}) {I : Type v} (P : I → Type w) :
    SqPFillFamily (discreteDep Γ.timesI2 I) (depDiscreteDep Γ.timesI2 P) where
  fill _ sq :=
    { val := sq.lu
      atL := (eq_of_heq sq.l_at0).symm
      atR := ((eq_of_heq sq.u_at0).symm.trans (eq_of_heq sq.u_at1)).trans (eq_of_heq sq.r_at0).symm
      atU := (eq_of_heq sq.u_at0).symm
      atD := ((eq_of_heq sq.l_at0).symm.trans (eq_of_heq sq.l_at1)).trans
        (eq_of_heq sq.d_at0).symm }
  natural {_ _} σ {_} _ sq :=
    HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm

/-! ### Boolean Vertex Maps and Substitutions -/

/-- Pullback of a Boolean vertex `v : Fin m → Bool` along `σ : CubeCat.mk m ⟶ CubeCat.mk n`. -/
def vertexMap {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (v : Fin m → Bool) : Fin n → Bool :=
  fun i ↦ FreeDeMorgan.evalBool v (σ.toFun i)

@[simp]
theorem vertexMap_id {n : ℕ} (v : Fin n → Bool) :
    vertexMap (𝟙 (CubeCat.mk n)) v = v := by
  funext i
  simp only [vertexMap, CubeHom.id_toFun, FreeDeMorgan.evalBool_var]

theorem vertexMap_comp {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (v : Fin k → Bool) :
    vertexMap (τ ≫ σ) v = vertexMap σ (vertexMap τ v) := by
  funext i
  change FreeDeMorgan.evalBool v ((τ ≫ σ).toFun i) =
    FreeDeMorgan.evalBool (fun j ↦ FreeDeMorgan.evalBool v (τ.toFun j)) (σ.toFun i)
  rw [CubeHom.comp_toFun, CubeHom.evalBool_eval]

/-- The `0`-cube morphism `mk 0 ⟶ mk n` selecting a Boolean vertex `v : Fin n → Bool`. -/
def vertexHom {n : ℕ} (v : Fin n → Bool) : CubeCat.mk 0 ⟶ CubeCat.mk n :=
  ⟨fun i ↦ if v i then ⊤ else ⊥⟩

/-- The `1`-cube constant morphism `weaken 0 ≫ vertexHom v : mk 1 ⟶ mk n`. -/
def vertexHom1 {n : ℕ} (v : Fin n → Bool) : CubeCat.mk 1 ⟶ CubeCat.mk n :=
  CubeHom.weaken 0 ≫ vertexHom v

private theorem freeDeMorgan_zero_eq_bot_or_top (x : FreeDeMorgan 0) : x = ⊥ ∨ x = ⊤ := by
  cases hx : x (FreeDeMorgan.botVal 0)
  · left
    apply DFunLike.ext
    intro w
    have hw : w = FreeDeMorgan.botVal 0 := funext fun ⟨k, _⟩ ↦ Fin.elim0 k
    rw [hw, hx, FreeDeMorgan.bot_apply]
  · right
    exact (FreeDeMorgan.eq_top_iff x).mpr hx

private theorem eval_vertexHom_eq {n : ℕ} (v : Fin n → Bool) (φ : FreeDeMorgan n) :
    CubeHom.eval (vertexHom v) φ = if FreeDeMorgan.evalBool v φ then ⊤ else ⊥ := by
  have hev : FreeDeMorgan.evalBool Fin.elim0 (CubeHom.eval (vertexHom v) φ) =
      FreeDeMorgan.evalBool v φ := by
    rw [CubeHom.evalBool_eval]
    congr 1
    funext k
    change FreeDeMorgan.evalBool Fin.elim0 (if v k then ⊤ else ⊥) = v k
    cases v k <;> simp
  rcases freeDeMorgan_zero_eq_bot_or_top (CubeHom.eval (vertexHom v) φ) with h | h
  · rw [h, FreeDeMorgan.evalBool_bot] at hev
    rw [h, ← hev]
    rfl
  · rw [h, FreeDeMorgan.evalBool_top] at hev
    rw [h, ← hev]
    rfl

private theorem eval_vertexHom_eq_top_iff {n : ℕ} (v : Fin n → Bool) (φ : FreeDeMorgan n) :
    CubeHom.eval (vertexHom v) φ = ⊤ ↔ FreeDeMorgan.evalBool v φ = true := by
  rw [eval_vertexHom_eq]
  cases FreeDeMorgan.evalBool v φ
  · simp [FreeDeMorgan.bot_ne_top]
  · simp

private theorem eval_vertexHom1_eq_top_iff {n : ℕ} (v : Fin n → Bool) (φ : FreeDeMorgan n) :
    CubeHom.eval (vertexHom1 v) φ = ⊤ ↔ FreeDeMorgan.evalBool v φ = true := by
  rw [vertexHom1, CubeHom.eval_comp, CubeHom.weaken_eval_eq_top_iff, eval_vertexHom_eq_top_iff]

private theorem vertexHom_comp {m n : ℕ} (v : Fin m → Bool)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    vertexHom v ≫ σ = vertexHom (vertexMap σ v) := by
  apply CubeHom.ext
  funext i
  rw [CubeHom.comp_toFun, eval_vertexHom_eq]
  rfl

private theorem vertexHom1_comp {m n : ℕ} (v : Fin m → Bool)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    vertexHom1 v ≫ σ = vertexHom1 (vertexMap σ v) := by
  rw [vertexHom1, Category.assoc, vertexHom_comp, ← vertexHom1]

private theorem vertexMap_vertexHom {n : ℕ} (v : Fin n → Bool) (u : Fin 0 → Bool) :
    vertexMap (vertexHom v) u = v := by
  funext i
  change FreeDeMorgan.evalBool u (if v i then ⊤ else ⊥) = v i
  cases v i <;> simp

private theorem vertexMap_vertexHom1 {n : ℕ} (v : Fin n → Bool) (u : Fin 1 → Bool) :
    vertexMap (vertexHom1 v) u = v := by
  rw [vertexHom1, vertexMap_comp, vertexMap_vertexHom]

private theorem vertexMap_snoc {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (r : FreeDeMorgan m) (v : Fin m → Bool) :
    vertexMap (CubeHom.snoc σ r) v =
      Fin.snoc (vertexMap σ v) (FreeDeMorgan.evalBool v r) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [vertexMap]
  · simp [vertexMap]

private theorem vertexMap_inst0 {n : ℕ} (v : Fin n → Bool) :
    vertexMap (CubeHom.inst0 n) v = Fin.snoc v false := by
  rw [CubeHom.inst0_eq_snoc, vertexMap_snoc, vertexMap_id, FreeDeMorgan.evalBool_bot]

private theorem vertexMap_inst1 {n : ℕ} (v : Fin n → Bool) :
    vertexMap (CubeHom.inst1 n) v = Fin.snoc v true := by
  rw [CubeHom.inst1_eq_snoc, vertexMap_snoc, vertexMap_id, FreeDeMorgan.evalBool_top]

private theorem vertexMap_weaken {n : ℕ} (v : Fin (n + 1) → Bool) :
    vertexMap (CubeHom.weaken n) v = fun k : Fin n ↦ v k.castSucc := by
  funext k
  change FreeDeMorgan.evalBool v ((CubeHom.weaken n).toFun k) = v k.castSucc
  rw [CubeHom.weaken_toFun, FreeDeMorgan.evalBool_var]

private theorem vertexMap_weaken2 {n : ℕ} (v : Fin (n + 2) → Bool) :
    vertexMap (CubeHom.weaken2 n) v = fun k : Fin n ↦ v k.castSucc.castSucc := by
  rw [CubeHom.weaken2_eq, vertexMap_comp, vertexMap_weaken, vertexMap_weaken]

/-! ### Section 2.1: Hofmann–Streicher Groupoid Model (`cubicalNerve`) -/

/-- An `n`-cube in the cubical nerve of a groupoid `G`: a functor from the indiscrete groupoid
on `{0, 1}^n` (`Fin n → Bool`) into `G`. -/
structure GroupoidCube (G : Type v) [Groupoid.{w} G] (n : ℕ) : Type (max v w) where
  /-- Assignment of a vertex object of `G` to every corner `v : Fin n → Bool`. -/
  obj : (Fin n → Bool) → G
  /-- Functorial isomorphism between any two corners of the cube. -/
  hom : ∀ u v : Fin n → Bool, obj u ⟶ obj v
  /-- Identity law on diagonal pairs. -/
  hom_id : ∀ u : Fin n → Bool, hom u u = 𝟙 (obj u)
  /-- Composition law on triples of corners. -/
  hom_comp : ∀ u v w : Fin n → Bool, hom u v ≫ hom v w = hom u w

namespace GroupoidCube

/-- Extensionality for `GroupoidCube` via pointwise object equality and `eqToHom`-conjugated
morphism equality. -/
theorem ext_eqToHom {G : Type v} [Groupoid.{w} G] {n : ℕ} {c₁ c₂ : GroupoidCube G n}
    (hobj : ∀ v, c₁.obj v = c₂.obj v)
    (hhom : ∀ u v, c₁.hom u v = eqToHom (hobj u) ≫ c₂.hom u v ≫ eqToHom (hobj v).symm) :
    c₁ = c₂ := by
  cases c₁ with
  | mk obj₁ hom₁ id₁ comp₁ =>
    cases c₂ with
    | mk obj₂ hom₂ id₂ comp₂ =>
      have ho : obj₁ = obj₂ := funext hobj
      subst ho
      congr 1
      funext u v
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hhom u v

/-- Inverse of `hom u v` is `hom v u`. -/
theorem inv_hom {G : Type v} [Groupoid.{w} G] {n : ℕ} (c : GroupoidCube G n)
    (u v : Fin n → Bool) : Groupoid.inv (c.hom u v) = c.hom v u := by
  rw [← Category.id_comp (c.hom v u), ← Groupoid.inv_comp (c.hom u v), Category.assoc,
    c.hom_comp u v u, c.hom_id, Category.comp_id]

private theorem hom_congr {G : Type v} [Groupoid.{w} G] {n : ℕ}
    (c : GroupoidCube G n) {u₁ u₂ v₁ v₂ : Fin n → Bool} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    c.hom u₁ v₁ = eqToHom (congrArg c.obj hu) ≫ c.hom u₂ v₂ ≫
      eqToHom (congrArg c.obj hv).symm := by
  subst hu; subst hv
  simp

/-- Restriction of a `GroupoidCube G n` along `σ : CubeCat.mk m ⟶ CubeCat.mk n`. -/
def subst {G : Type v} [Groupoid.{w} G] {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (c : GroupoidCube G n) : GroupoidCube G m where
  obj v := c.obj (vertexMap σ v)
  hom u v := c.hom (vertexMap σ u) (vertexMap σ v)
  hom_id u := c.hom_id (vertexMap σ u)
  hom_comp u v w := c.hom_comp (vertexMap σ u) (vertexMap σ v) (vertexMap σ w)

theorem subst_id {G : Type v} [Groupoid.{w} G] {n : ℕ} (c : GroupoidCube G n) :
    c.subst (𝟙 (CubeCat.mk n)) = c :=
  ext_eqToHom (fun v ↦ congrArg c.obj (vertexMap_id v)) fun u v ↦
    c.hom_congr (vertexMap_id u) (vertexMap_id v)

theorem subst_comp {G : Type v} [Groupoid.{w} G] {k m n : ℕ}
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (c : GroupoidCube G n) :
    c.subst (τ ≫ σ) = (c.subst σ).subst τ :=
  ext_eqToHom (fun v ↦ congrArg c.obj (vertexMap_comp τ σ v)) fun u v ↦
    c.hom_congr (vertexMap_comp τ σ u) (vertexMap_comp τ σ v)

end GroupoidCube

/-- Underlying dependent presheaf of the cubical nerve of a groupoid `G` over `Γ`. -/
@[expose]
def KanType.cubicalNerveDep (Γ : CubicalSet.{u}) (G : Type v) [Groupoid.{w} G] :
    DepPresheaf.{u, max v w} Γ where
  obj {n} _ := GroupoidCube G n
  subst {_ _} σ {_} c := c.subst σ
  subst_id {_ _} c := heq_of_eq c.subst_id
  subst_comp {_ _ _} τ σ {_} c := heq_of_eq (c.subst_comp τ σ)

private theorem eqToHom_inv {G : Type v} [Groupoid.{w} G] {x y : G} (h : x = y) :
    Groupoid.inv (eqToHom h) = eqToHom h.symm := by
  subst h
  simp

private theorem groupoid_inv_comp {G : Type v} [Groupoid.{w} G] {x y z : G}
    (f : x ⟶ y) (g : y ⟶ z) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
  rw [← Category.comp_id (Groupoid.inv (f ≫ g)), ← Groupoid.comp_inv f, ← Category.assoc,
    ← Category.comp_id (Groupoid.inv (f ≫ g) ≫ f), ← Groupoid.comp_inv g, ← Category.assoc,
    Category.assoc (Groupoid.inv (f ≫ g)), Groupoid.inv_comp, Category.id_comp]

private theorem groupoidCube_hom_of_eq {G : Type v} [Groupoid.{w} G] {n : ℕ}
    {c₁ c₂ : GroupoidCube G n} (hc : c₁ = c₂) (u v : Fin n → Bool) :
    c₁.hom u v = eqToHom (congrArg (fun c ↦ c.obj u) hc) ≫ c₂.hom u v ≫
      eqToHom (congrArg (fun c ↦ c.obj v) hc).symm := by
  subst hc
  simp

private theorem groupoidCube_hom_subst_eq {G : Type v} [Groupoid.{w} G] {m n : ℕ}
    {σ : CubeCat.mk m ⟶ CubeCat.mk n} {c : GroupoidCube G m} {H : GroupoidCube G n}
    (heq : H.subst σ = c) {u v : Fin m → Bool} {u' v' : Fin n → Bool}
    (hu : vertexMap σ u = u') (hv : vertexMap σ v = v')
    (hobjU : c.obj u = H.obj u') (hobjV : c.obj v = H.obj v') :
    c.hom u v = eqToHom hobjU ≫ H.hom u' v' ≫ eqToHom hobjV.symm := by
  subst heq; subst hu; subst hv
  dsimp only [GroupoidCube.subst] at hobjU hobjV ⊢
  change H.hom (vertexMap σ u) (vertexMap σ v) =
    eqToHom rfl ≫ H.hom (vertexMap σ u) (vertexMap σ v) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem nerveTube_base_obj {Γ : CubicalSet.{u}} {G : Type v} [Groupoid.{w} G] {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (cubicalNerveDep Γ G) γ φ) (a₀ : GroupoidCube G n)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀.subst σ = u.app σ ⊥ h)
    (v : Fin n → Bool) (hv : FreeDeMorgan.evalBool v φ = true) :
    a₀.obj v =
      (u.app (vertexHom1 v) (FreeDeMorgan.var 0)
        ((eval_vertexHom1_eq_top_iff v φ).mpr hv)).obj (fun _ ↦ false) := by
  have hφv : CubeHom.eval (vertexHom v) φ = ⊤ := (eval_vertexHom_eq_top_iff v φ).mpr hv
  have hφv1 : CubeHom.eval (vertexHom1 v) φ = ⊤ := (eval_vertexHom1_eq_top_iff v φ).mpr hv
  have hnat : (u.app (vertexHom1 v) (FreeDeMorgan.var 0) hφv1).subst (CubeHom.inst0 0) =
      u.app (vertexHom v) ⊥ hφv := by
    apply eq_of_heq
    refine HEq.trans (u.natural (CubeHom.inst0 0) (vertexHom1 v) (FreeDeMorgan.var 0) hφv1) ?_
    exact u.app_heq
      (by rw [vertexHom1, ← Category.assoc, CubeHom.inst_comp_weaken, Category.id_comp])
      (CubeHom.inst_eval_last ⊥) _ hφv
  have heq : a₀.subst (vertexHom v) =
      (u.app (vertexHom1 v) (FreeDeMorgan.var 0) hφv1).subst (CubeHom.inst0 0) :=
    (hagree (vertexHom v) hφv).trans hnat.symm
  have h0 := congrArg (fun c : GroupoidCube G 0 ↦ c.obj Fin.elim0) heq
  change a₀.obj (vertexMap (vertexHom v) Fin.elim0) =
    (u.app (vertexHom1 v) (FreeDeMorgan.var 0) hφv1).obj (vertexMap (CubeHom.inst0 0) Fin.elim0)
    at h0
  rw [vertexMap_vertexHom] at h0
  have hfalse : vertexMap (CubeHom.inst0 0) Fin.elim0 = fun _ ↦ false := by
    funext i
    have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    rw [vertexMap_inst0, Fin.snoc_last]
  rwa [hfalse] at h0

private def nerveHcompObj {Γ : CubicalSet.{u}} {G : Type v} [Groupoid.{w} G] {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (cubicalNerveDep Γ G) γ φ) (a₀ : GroupoidCube G n)
    (v : Fin n → Bool) : G :=
  if hv : FreeDeMorgan.evalBool v φ = true then
    (u.app (vertexHom1 v) (FreeDeMorgan.var 0)
      ((eval_vertexHom1_eq_top_iff v φ).mpr hv)).obj (fun _ ↦ true)
  else
    a₀.obj v

private def nerveHcompTrans {Γ : CubicalSet.{u}} {G : Type v} [Groupoid.{w} G] {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (cubicalNerveDep Γ G) γ φ) (a₀ : GroupoidCube G n)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀.subst σ = u.app σ ⊥ h)
    (v : Fin n → Bool) : a₀.obj v ⟶ nerveHcompObj u a₀ v :=
  if hv : FreeDeMorgan.evalBool v φ = true then
    let c := u.app (vertexHom1 v) (FreeDeMorgan.var 0) ((eval_vertexHom1_eq_top_iff v φ).mpr hv)
    eqToHom (nerveTube_base_obj u a₀ hagree v hv) ≫
      c.hom (fun _ ↦ false) (fun _ ↦ true) ≫
      eqToHom (by dsimp only [nerveHcompObj]; rw [dite_eq_left_of_eq_true (eq_true hv)])
  else
    eqToHom (by dsimp only [nerveHcompObj]; rw [dite_eq_right_of_eq_false (eq_false hv)])

/-- Homogeneous composition on `cubicalNerveDep Γ G`: shifts each vertex `v` with `φ(v) = true`
along the 1-cube of the partial tube at `v` and conjugates all morphisms accordingly. -/
private def nerveHcomp {Γ : CubicalSet.{u}} {G : Type v} [Groupoid.{w} G] {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (cubicalNerveDep Γ G) γ φ) (a₀ : GroupoidCube G n)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀.subst σ = u.app σ ⊥ h) : GroupoidCube G n where
  obj := nerveHcompObj u a₀
  hom v₁ v₂ :=
    Groupoid.inv (nerveHcompTrans u a₀ hagree v₁) ≫ a₀.hom v₁ v₂ ≫ nerveHcompTrans u a₀ hagree v₂
  hom_id v := by
    rw [a₀.hom_id, Category.id_comp, Groupoid.inv_comp]
  hom_comp v₁ v₂ v₃ := by
    simp only [Category.assoc]
    rw [← Category.assoc (nerveHcompTrans u a₀ hagree v₂), Groupoid.comp_inv, Category.id_comp,
      ← Category.assoc (a₀.hom v₁ v₂), a₀.hom_comp]

private theorem nerveHcomp_eq {Γ : CubicalSet.{u}} {G : Type v} [Groupoid.{w} G] {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (cubicalNerveDep Γ G) γ φ) (a₀ : GroupoidCube G n)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀.subst σ = u.app σ ⊥ h)
    (hφ : φ = ⊤) :
    nerveHcomp γ φ u a₀ hagree ≍
      u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
  apply heq_of_eq
  have hφw : CubeHom.eval (CubeHom.weaken n) φ = ⊤ := by rw [hφ, CubeHom.eval_top]
  have hφid : CubeHom.eval (𝟙 (CubeCat.mk n)) φ = ⊤ := by rw [hφ, CubeHom.eval_top]
  let H : GroupoidCube G (n + 1) := u.app (CubeHom.weaken n) (FreeDeMorgan.var (Fin.last n)) hφw
  let topC : GroupoidCube G n := u.app (𝟙 (CubeCat.mk n)) ⊤ hφid
  change nerveHcomp γ φ u a₀ hagree = topC
  have hH0 : H.subst (CubeHom.inst0 n) = a₀ := by
    have h1 : H.subst (CubeHom.inst0 n) = u.app (𝟙 (CubeCat.mk n)) ⊥ hφid := by
      apply eq_of_heq
      refine HEq.trans (u.natural (CubeHom.inst0 n) (CubeHom.weaken n) _ hφw) ?_
      exact u.app_heq (CubeHom.inst_comp_weaken ⊥) (CubeHom.inst_eval_last ⊥) _ _
    have h2 : a₀.subst (𝟙 (CubeCat.mk n)) = u.app (𝟙 (CubeCat.mk n)) ⊥ hφid :=
      hagree (𝟙 (CubeCat.mk n)) hφid
    rw [a₀.subst_id] at h2
    exact h1.trans h2.symm
  have hH1 : H.subst (CubeHom.inst1 n) = topC := by
    apply eq_of_heq
    refine HEq.trans (u.natural (CubeHom.inst1 n) (CubeHom.weaken n) _ hφw) ?_
    exact u.app_heq (CubeHom.inst_comp_weaken ⊤) (CubeHom.inst_eval_last ⊤) _ _
  have hEdge : ∀ v : Fin n → Bool,
      let hv : FreeDeMorgan.evalBool v φ = true := FreeDeMorgan.evalBool_eq_true_of_eq_top hφ v
      H.subst (CubeHom.snoc (vertexHom1 v) (FreeDeMorgan.var 0)) =
        u.app (vertexHom1 v) (FreeDeMorgan.var 0) ((eval_vertexHom1_eq_top_iff v φ).mpr hv) := by
    intro v
    apply eq_of_heq
    refine HEq.trans (u.natural (CubeHom.snoc (vertexHom1 v) (FreeDeMorgan.var 0))
      (CubeHom.weaken n) (FreeDeMorgan.var (Fin.last n)) hφw) ?_
    exact u.app_heq (CubeHom.snoc_comp_weaken _ _)
      (by rw [CubeHom.eval_var, CubeHom.snoc_toFun_last]) _ _
  have hvmap : ∀ (v : Fin n → Bool) (b : Bool),
      vertexMap (CubeHom.snoc (vertexHom1 v) (FreeDeMorgan.var 0)) (fun _ ↦ b) = Fin.snoc v b := by
    intro v b
    rw [vertexMap_snoc, vertexMap_vertexHom1, FreeDeMorgan.evalBool_var]
  have hobj_a0 : ∀ v : Fin n → Bool, a₀.obj v = H.obj (Fin.snoc v false) := fun v ↦ by
    have h := congrArg (fun c : GroupoidCube G n ↦ c.obj v) hH0.symm
    change a₀.obj v = H.obj (vertexMap (CubeHom.inst0 n) v) at h
    rwa [vertexMap_inst0] at h
  have hobj_H1 : ∀ v : Fin n → Bool, H.obj (Fin.snoc v true) = topC.obj v := fun v ↦ by
    have h := congrArg (fun c : GroupoidCube G n ↦ c.obj v) hH1
    change H.obj (vertexMap (CubeHom.inst1 n) v) = topC.obj v at h
    rwa [vertexMap_inst1] at h
  have hobj_top : ∀ v : Fin n → Bool,
      nerveHcompObj u a₀ v = topC.obj v := fun v ↦ by
    have hv : FreeDeMorgan.evalBool v φ = true := FreeDeMorgan.evalBool_eq_true_of_eq_top hφ v
    dsimp only [nerveHcompObj]
    rw [dite_eq_left_of_eq_true (eq_true hv)]
    have h1 := congrArg (fun c : GroupoidCube G 1 ↦ c.obj (fun _ ↦ true)) (hEdge v).symm
    change (u.app (vertexHom1 v) (FreeDeMorgan.var 0) _).obj (fun _ ↦ true) =
      H.obj (vertexMap (CubeHom.snoc (vertexHom1 v) (FreeDeMorgan.var 0)) (fun _ ↦ true)) at h1
    rw [hvmap] at h1
    exact h1.trans (hobj_H1 v)
  have htrans : ∀ v : Fin n → Bool,
      nerveHcompTrans u a₀ hagree v =
        eqToHom (hobj_a0 v) ≫ H.hom (Fin.snoc v false) (Fin.snoc v true) ≫
          eqToHom ((hobj_H1 v).trans (hobj_top v).symm) := fun v ↦ by
    have hv : FreeDeMorgan.evalBool v φ = true := FreeDeMorgan.evalBool_eq_true_of_eq_top hφ v
    unfold nerveHcompTrans
    rw [dite_eq_left_of_eq_true (eq_true hv)]
    dsimp only
    have hstep := groupoidCube_hom_subst_eq (hEdge v) (hvmap v false) (hvmap v true)
      ((nerveTube_base_obj u a₀ hagree v hv).symm.trans (hobj_a0 v))
      (by
        have h := congrArg (fun c : GroupoidCube G 1 ↦ c.obj (fun _ ↦ true)) (hEdge v).symm
        change _ = H.obj (vertexMap (CubeHom.snoc (vertexHom1 v) (FreeDeMorgan.var 0))
          (fun _ ↦ true)) at h
        rwa [hvmap] at h)
    rw [hstep]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine GroupoidCube.ext_eqToHom hobj_top fun v₁ v₂ ↦ ?_
  change Groupoid.inv (nerveHcompTrans u a₀ hagree v₁) ≫ a₀.hom v₁ v₂ ≫
      nerveHcompTrans u a₀ hagree v₂ =
    eqToHom (hobj_top v₁) ≫ topC.hom v₁ v₂ ≫ eqToHom (hobj_top v₂).symm
  have ha0 : a₀.hom v₁ v₂ =
      eqToHom (hobj_a0 v₁) ≫ H.hom (Fin.snoc v₁ false) (Fin.snoc v₂ false) ≫
        eqToHom (hobj_a0 v₂).symm :=
    groupoidCube_hom_subst_eq hH0 (vertexMap_inst0 v₁) (vertexMap_inst0 v₂)
      (hobj_a0 v₁) (hobj_a0 v₂)
  have htop : topC.hom v₁ v₂ =
      eqToHom (hobj_H1 v₁).symm ≫ H.hom (Fin.snoc v₁ true) (Fin.snoc v₂ true) ≫
        eqToHom (hobj_H1 v₂) :=
    groupoidCube_hom_subst_eq hH1 (vertexMap_inst1 v₁) (vertexMap_inst1 v₂)
      (hobj_H1 v₁).symm (hobj_H1 v₂).symm
  rw [htrans v₁, htrans v₂, ha0, htop]
  rw [groupoid_inv_comp, groupoid_inv_comp, eqToHom_inv, eqToHom_inv, H.inv_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (H.hom (Fin.snoc v₁ true) (Fin.snoc v₁ false)), H.hom_comp,
    ← Category.assoc (H.hom (Fin.snoc v₁ true) (Fin.snoc v₂ false)), H.hom_comp]
  simp only [eqToHom_trans]

private theorem subst_nerveHcomp {Γ : CubicalSet.{u}} {G : Type v} [Groupoid.{w} G] {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (cubicalNerveDep Γ G) γ φ) (a₀ : GroupoidCube G n)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀.subst σ = u.app σ ⊥ h) :
    (nerveHcomp γ φ u a₀ hagree).subst τ =
      nerveHcomp (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ) (a₀.subst τ)
        (fun σ h ↦ eq_of_heq (HEq.trans
          (HEq.trans (heq_of_eq (a₀.subst_comp σ τ).symm)
            (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))))
          (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)) := by
  let hagree' : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk m)
      (h : CubeHom.eval σ (CubeHom.eval τ φ) = ⊤),
      (a₀.subst τ).subst σ = (u.reindex τ).app σ ⊥ h :=
    fun σ h ↦ eq_of_heq (HEq.trans
      (HEq.trans (heq_of_eq (a₀.subst_comp σ τ).symm)
        (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))))
      (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)
  have heval : ∀ v : Fin m → Bool,
      FreeDeMorgan.evalBool v (CubeHom.eval τ φ) =
        FreeDeMorgan.evalBool (vertexMap τ v) φ := fun v ↦
    CubeHom.evalBool_eval v τ φ
  have happ : ∀ (v : Fin m → Bool) (hv : FreeDeMorgan.evalBool (vertexMap τ v) φ = true),
      u.app (vertexHom1 (vertexMap τ v)) (FreeDeMorgan.var 0)
        ((eval_vertexHom1_eq_top_iff _ φ).mpr hv) =
      (u.reindex τ).app (vertexHom1 v) (FreeDeMorgan.var 0)
        ((eval_vertexHom1_eq_top_iff v _).mpr ((heval v).trans hv)) := fun v hv ↦ by
    apply eq_of_heq
    refine HEq.symm (HEq.trans (PartialTube.reindex_app_heq u τ (vertexHom1 v) _ _) ?_)
    exact u.app_heq (vertexHom1_comp v τ) rfl _ _
  have hobj : ∀ v : Fin m → Bool,
      nerveHcompObj u a₀ (vertexMap τ v) = nerveHcompObj (u.reindex τ) (a₀.subst τ) v :=
    fun v ↦ by
      unfold nerveHcompObj
      by_cases hv : FreeDeMorgan.evalBool (vertexMap τ v) φ = true
      · have hv' : FreeDeMorgan.evalBool v (CubeHom.eval τ φ) = true := (heval v).trans hv
        rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv')]
        exact congrArg (fun c : GroupoidCube G 1 ↦ c.obj (fun _ ↦ true)) (happ v hv)
      · have hv' : ¬FreeDeMorgan.evalBool v (CubeHom.eval τ φ) = true := by rwa [heval v]
        rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv')]
        rfl
  have htrans : ∀ v : Fin m → Bool,
      nerveHcompTrans u a₀ hagree (vertexMap τ v) =
        nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v ≫ eqToHom (hobj v).symm := fun v ↦ by
    unfold nerveHcompTrans
    by_cases hv : FreeDeMorgan.evalBool (vertexMap τ v) φ = true
    · have hv' : FreeDeMorgan.evalBool v (CubeHom.eval τ φ) = true := (heval v).trans hv
      rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv')]
      dsimp only
      rw [groupoidCube_hom_of_eq (happ v hv)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      rfl
    · have hv' : ¬FreeDeMorgan.evalBool v (CubeHom.eval τ φ) = true := by rwa [heval v]
      rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv'),
        eqToHom_trans]
      rfl
  refine GroupoidCube.ext_eqToHom hobj fun v₁ v₂ ↦ ?_
  change Groupoid.inv (nerveHcompTrans u a₀ hagree (vertexMap τ v₁)) ≫
      a₀.hom (vertexMap τ v₁) (vertexMap τ v₂) ≫
      nerveHcompTrans u a₀ hagree (vertexMap τ v₂) =
    eqToHom (hobj v₁) ≫ (Groupoid.inv (nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v₁) ≫
      (a₀.subst τ).hom v₁ v₂ ≫ nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v₂) ≫
      eqToHom (hobj v₂).symm
  have hinv1 : Groupoid.inv (nerveHcompTrans u a₀ hagree (vertexMap τ v₁)) =
      eqToHom (hobj v₁) ≫ Groupoid.inv (nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v₁) := by
    rw [← eqToHom_inv (hobj v₁).symm, ← groupoid_inv_comp]
    exact congrArg Groupoid.inv (htrans v₁)
  rw [hinv1, htrans v₂]
  have hassoc : (eqToHom (hobj v₁) ≫
      Groupoid.inv (nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v₁)) ≫
      (a₀.subst τ).hom v₁ v₂ ≫
      (nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v₂ ≫ eqToHom (hobj v₂).symm) =
    eqToHom (hobj v₁) ≫ (Groupoid.inv (nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v₁) ≫
      (a₀.subst τ).hom v₁ v₂ ≫ nerveHcompTrans (u.reindex τ) (a₀.subst τ) hagree' v₂) ≫
      eqToHom (hobj v₂).symm := by
    simp only [Category.assoc]
  exact hassoc

/-- The Hofmann–Streicher groupoid model as a Kan cubical type over any context `Γ`
(Section 2.1, `paper.md` line 117). -/
def KanType.cubicalNerve (Γ : CubicalSet.{u}) (G : Type v) [Groupoid.{w} G] :
    KanType.{u, max v w} Γ where
  toDepPresheaf := cubicalNerveDep Γ G
  hcomp := nerveHcomp
  hcomp_eq := nerveHcomp_eq
  subst_hcomp := subst_nerveHcomp
  transp _ _ _ a₀ := a₀
  transp_eq _ _ _ _ _ := HEq.rfl
  subst_transp τ _ _ _ a₀ :=
    ((cubicalNerveDep Γ G).castObj_heq _ ((cubicalNerveDep Γ G).subst τ a₀)).symm

/-- The single-object groupoid of automorphisms of `Bool` (`id` and `not`, Section 1 line 73). -/
abbrev BoolAutGroupoid : Type := SingleObj (Equiv.Perm Bool)

/-- The unique `0`-cube of `cubicalNerveDep terminal BoolAutGroupoid`. -/
def boolAutBase : GroupoidCube BoolAutGroupoid 0 where
  obj _ := SingleObj.star (Equiv.Perm Bool)
  hom _ _ := 𝟙 (SingleObj.star (Equiv.Perm Bool))
  hom_id _ := rfl
  hom_comp _ _ _ := by simp

private theorem groupoidCube0_eq_boolAutBase (c : GroupoidCube BoolAutGroupoid 0) :
    c = boolAutBase := by
  refine GroupoidCube.ext_eqToHom (fun _ ↦ Subsingleton.elim _ _) fun u v ↦ ?_
  have huv : u = v := Subsingleton.elim u v
  subst huv
  rw [c.hom_id]
  simp [boolAutBase]

/-- The 1-loop in `BoolAutGroupoid` classified by an automorphism `g : Equiv.Perm Bool`. -/
def boolAutLoop (g : Equiv.Perm Bool) :
    Path (cubicalNerveDep CubicalSet.terminal BoolAutGroupoid) (γ := PUnit.unit)
      boolAutBase boolAutBase where
  val :=
    { obj := fun _ ↦ SingleObj.star (Equiv.Perm Bool)
      hom := fun u v ↦
        (match u 0, v 0 with
        | false, true => g
        | true, false => g⁻¹
        | false, false => (1 : Equiv.Perm Bool)
        | true, true => (1 : Equiv.Perm Bool) : Equiv.Perm Bool)
      hom_id := fun u ↦ by cases u 0 <;> rfl
      hom_comp := fun u v w ↦ by
        cases hu : u 0 <;> cases hv : v 0 <;> cases hw : w 0 <;>
          simp [CategoryStruct.comp] }
  at0 := heq_of_eq (groupoidCube0_eq_boolAutBase _)
  at1 := heq_of_eq (groupoidCube0_eq_boolAutBase _)

private theorem vertexMap_faceL {n : ℕ} (v : Fin (n + 1) → Bool) :
    vertexMap (CubeHom.faceL n) v =
      Fin.snoc (Fin.snoc (fun k : Fin n ↦ v k.castSucc) false) (v (Fin.last n)) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change FreeDeMorgan.evalBool v ((CubeHom.faceL n).toFun (Fin.last (n + 1))) = _
    rw [← CubeHom.eval_var, CubeHom.faceL_eval_last, FreeDeMorgan.evalBool_var, Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change FreeDeMorgan.evalBool v ((CubeHom.faceL n).toFun (Fin.last n).castSucc) = _
      rw [← CubeHom.eval_var, CubeHom.faceL_eval_penult, FreeDeMorgan.evalBool_bot,
        Fin.snoc_castSucc, Fin.snoc_last]
    · have hk : vertexMap (CubeHom.faceL n ≫ CubeHom.weaken2 n) v k =
          vertexMap (CubeHom.weaken n) v k := by rw [CubeHom.faceL_comp_weaken2]
      rw [vertexMap_comp, vertexMap_weaken2, vertexMap_weaken] at hk
      simpa only [Fin.snoc_castSucc] using hk

private theorem vertexMap_faceR {n : ℕ} (v : Fin (n + 1) → Bool) :
    vertexMap (CubeHom.faceR n) v =
      Fin.snoc (Fin.snoc (fun k : Fin n ↦ v k.castSucc) true) (v (Fin.last n)) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change FreeDeMorgan.evalBool v ((CubeHom.faceR n).toFun (Fin.last (n + 1))) = _
    rw [← CubeHom.eval_var, CubeHom.faceR_eval_last, FreeDeMorgan.evalBool_var, Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change FreeDeMorgan.evalBool v ((CubeHom.faceR n).toFun (Fin.last n).castSucc) = _
      rw [← CubeHom.eval_var, CubeHom.faceR_eval_penult, FreeDeMorgan.evalBool_top,
        Fin.snoc_castSucc, Fin.snoc_last]
    · have hk : vertexMap (CubeHom.faceR n ≫ CubeHom.weaken2 n) v k =
          vertexMap (CubeHom.weaken n) v k := by rw [CubeHom.faceR_comp_weaken2]
      rw [vertexMap_comp, vertexMap_weaken2, vertexMap_weaken] at hk
      simpa only [Fin.snoc_castSucc] using hk

private theorem vertexMap_faceU {n : ℕ} (v : Fin (n + 1) → Bool) :
    vertexMap (CubeHom.faceU n) v = Fin.snoc v false := by
  rw [CubeHom.faceU_eq_inst0, vertexMap_inst0]

private theorem vertexMap_faceD {n : ℕ} (v : Fin (n + 1) → Bool) :
    vertexMap (CubeHom.faceD n) v = Fin.snoc v true := by
  rw [CubeHom.faceD_eq_inst1, vertexMap_inst1]

/-- The identity loop and the Boolean negation loop (`Equiv.swap true false`) admit no 2-path
in the cubical nerve of `BoolAutGroupoid` (Sections 1 & 2.1, `paper.md` lines 73, 117). -/
theorem no_path2_boolAutGroupoid :
    IsEmpty (Path2 (cubicalNerveDep CubicalSet.terminal BoolAutGroupoid)
      (boolAutLoop 1) (boolAutLoop (Equiv.swap true false))) := by
  refine ⟨fun α ↦ ?_⟩
  let c : GroupoidCube BoolAutGroupoid 2 := α.val
  let v00 : Fin 2 → Bool := Fin.snoc (Fin.snoc Fin.elim0 false) false
  let v10 : Fin 2 → Bool := Fin.snoc (Fin.snoc Fin.elim0 true) false
  let v01 : Fin 2 → Bool := Fin.snoc (Fin.snoc Fin.elim0 false) true
  let v11 : Fin 2 → Bool := Fin.snoc (Fin.snoc Fin.elim0 true) true
  let w0 : Fin 1 → Bool := Fin.snoc Fin.elim0 false
  let w1 : Fin 1 → Bool := Fin.snoc Fin.elim0 true
  have hL : c.subst (CubeHom.faceL 0) = (boolAutLoop 1).val := eq_of_heq α.atL
  have hR : c.subst (CubeHom.faceR 0) = (boolAutLoop (Equiv.swap true false)).val := eq_of_heq α.atR
  have hU : c.subst (CubeHom.faceU 0) = boolAutBase.subst (CubeHom.weaken 0) :=
    (eq_of_heq α.atU).trans
      (Path.refl_val (cubicalNerveDep CubicalSet.terminal BoolAutGroupoid) (γ := PUnit.unit)
        boolAutBase)
  have hD : c.subst (CubeHom.faceD 0) = boolAutBase.subst (CubeHom.weaken 0) :=
    (eq_of_heq α.atD).trans
      (Path.refl_val (cubicalNerveDep CubicalSet.terminal BoolAutGroupoid) (γ := PUnit.unit)
        boolAutBase)
  have hfn0 : ∀ (f : Fin 0 → Bool), f = Fin.elim0 := fun f ↦ funext fun k ↦ Fin.elim0 k
  have hvmL0 : vertexMap (CubeHom.faceL 0) w0 = v00 := by
    rw [vertexMap_faceL, hfn0 (fun k : Fin 0 ↦ w0 k.castSucc)]; rfl
  have hvmL1 : vertexMap (CubeHom.faceL 0) w1 = v01 := by
    rw [vertexMap_faceL, hfn0 (fun k : Fin 0 ↦ w1 k.castSucc)]; rfl
  have hvmR0 : vertexMap (CubeHom.faceR 0) w0 = v10 := by
    rw [vertexMap_faceR, hfn0 (fun k : Fin 0 ↦ w0 k.castSucc)]; rfl
  have hvmR1 : vertexMap (CubeHom.faceR 0) w1 = v11 := by
    rw [vertexMap_faceR, hfn0 (fun k : Fin 0 ↦ w1 k.castSucc)]; rfl
  have hvmU0 : vertexMap (CubeHom.faceU 0) w0 = v00 := by rw [vertexMap_faceU]
  have hvmU1 : vertexMap (CubeHom.faceU 0) w1 = v10 := by rw [vertexMap_faceU]
  have hvmD0 : vertexMap (CubeHom.faceD 0) w0 = v01 := by rw [vertexMap_faceD]
  have hvmD1 : vertexMap (CubeHom.faceD 0) w1 = v11 := by rw [vertexMap_faceD]
  have hw0 : w0 0 = false := by rfl
  have hw1 : w1 0 = true := by rfl
  have heL : c.hom v00 v01 = (1 : Equiv.Perm Bool) := by
    have h := groupoidCube_hom_of_eq hL w0 w1
    change c.hom (vertexMap (CubeHom.faceL 0) w0) (vertexMap (CubeHom.faceL 0) w1) = _ at h
    rw [hvmL0, hvmL1] at h
    simpa [boolAutLoop, hw0, hw1] using h
  have heR : c.hom v10 v11 = Equiv.swap true false := by
    have h := groupoidCube_hom_of_eq hR w0 w1
    change c.hom (vertexMap (CubeHom.faceR 0) w0) (vertexMap (CubeHom.faceR 0) w1) = _ at h
    rw [hvmR0, hvmR1] at h
    simpa [boolAutLoop, hw0, hw1] using h
  have heU : c.hom v00 v10 = (1 : Equiv.Perm Bool) := by
    have h := groupoidCube_hom_of_eq hU w0 w1
    change c.hom (vertexMap (CubeHom.faceU 0) w0) (vertexMap (CubeHom.faceU 0) w1) = _ at h
    rw [hvmU0, hvmU1] at h
    exact h.trans (by simp [boolAutBase, GroupoidCube.subst]; rfl)
  have heD : c.hom v01 v11 = (1 : Equiv.Perm Bool) := by
    have h := groupoidCube_hom_of_eq hD w0 w1
    change c.hom (vertexMap (CubeHom.faceD 0) w0) (vertexMap (CubeHom.faceD 0) w1) = _ at h
    rw [hvmD0, hvmD1] at h
    exact h.trans (by simp [boolAutBase, GroupoidCube.subst]; rfl)
  have hsq : c.hom v00 v01 ≫ c.hom v01 v11 = c.hom v00 v10 ≫ c.hom v10 v11 :=
    (c.hom_comp v00 v01 v11).trans (c.hom_comp v00 v10 v11).symm
  rw [heL, heD, heU, heR] at hsq
  have hperm : (1 : Equiv.Perm Bool) = Equiv.swap true false := by
    simpa [CategoryStruct.comp] using hsq
  have hbool := congrArg (fun e : Equiv.Perm Bool ↦ e true) hperm
  simp at hbool

/-- Refutation of UIP (`IsSet`) in the Hofmann–Streicher groupoid model (Section 2.1). -/
theorem not_isSet_boolAutGroupoid :
    IsEmpty (IsSet (cubicalNerveDep CubicalSet.terminal BoolAutGroupoid)) :=
  ⟨fun h ↦ no_path2_boolAutGroupoid.false
    (h.set (boolAutLoop 1) (boolAutLoop (Equiv.swap true false)))⟩

/-- Refutation of `SqFill` in the Hofmann–Streicher groupoid model (Section 2.1 & Prop 4.5). -/
theorem not_sqFill_boolAutGroupoid :
    IsEmpty (SqFill (cubicalNerveDep CubicalSet.terminal BoolAutGroupoid)) :=
  ⟨fun h ↦ not_isSet_boolAutGroupoid.false (sqFillToIsSet h)⟩

/-- Refutation of `SqPFill` in the Hofmann–Streicher groupoid model (Section 2.1 & Def 4.12). -/
theorem not_sqPFill_boolAutGroupoid :
    IsEmpty (SqPFill ((cubicalNerveDep CubicalSet.terminal BoolAutGroupoid).reindex
      (CubicalSet.timesI2Fst CubicalSet.terminal))) :=
  ⟨fun h ↦ not_sqFill_boolAutGroupoid.false (sqFill_of_sqPFill_const h)⟩

/-! ### Section 2.3.2: Non-Regular Kan Cubical Type Witness -/

/-- Dependent presheaf of `Bool`-valued corner assignments `(Fin n → Bool) → Bool` (the indiscrete
groupoid on `Bool`), used to witness a Kan type without strict regularity (Section 2.3.2). -/
@[expose]
def KanType.nonRegularBoolDep (Γ : CubicalSet.{u}) : DepPresheaf.{u, 0} Γ where
  obj {n} _ := (Fin n → Bool) → Bool
  subst {_ _} σ {_} f := fun v ↦ f (vertexMap σ v)
  subst_id {_ _} f := heq_of_eq (funext fun v ↦ congrArg f (vertexMap_id v))
  subst_comp {_ _ _} τ σ {_} f := heq_of_eq (funext fun v ↦ congrArg f (vertexMap_comp τ σ v))

/-- A genuine Kan cubical type whose `transp` flips every vertex where `φ(v) = false`, thereby
satisfying `transp_eq` (at `φ = ⊤`) and strict naturality while violating regularity at `φ = ⊥`
(Section 2.3.2, `paper.md` line 197). -/
def KanType.nonRegularBool (Γ : CubicalSet.{u}) : KanType.{u, 0} Γ where
  toDepPresheaf := nonRegularBoolDep Γ
  hcomp _ φ u a₀ _ := fun v ↦
    if hv : FreeDeMorgan.evalBool v φ = true then
      u.app (vertexHom v) ⊤ ((eval_vertexHom_eq_top_iff v φ).mpr hv) Fin.elim0
    else
      a₀ v
  hcomp_eq {n} _ φ u _ _ hφ := by
    apply heq_of_eq
    funext v
    have hv : FreeDeMorgan.evalBool v φ = true := FreeDeMorgan.evalBool_eq_true_of_eq_top hφ v
    simp only [hv, ↓reduceDIte]
    have hnat : (nonRegularBoolDep Γ).subst (vertexHom v)
        (u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])) =
        u.app (vertexHom v) ⊤ ((eval_vertexHom_eq_top_iff v φ).mpr hv) := by
      apply eq_of_heq
      refine HEq.trans (u.natural (vertexHom v) (𝟙 (CubeCat.mk n)) ⊤ _) ?_
      exact u.app_heq (Category.comp_id _) (CubeHom.eval_top _) _ _
    have h0 := congrArg (fun f : (Fin 0 → Bool) → Bool ↦ f Fin.elim0) hnat
    change (u.app (𝟙 (CubeCat.mk n)) ⊤ _) (vertexMap (vertexHom v) Fin.elim0) = _ at h0
    rw [vertexMap_vertexHom] at h0
    exact h0.symm
  subst_hcomp τ _ φ u a₀ _ := by
    funext v
    change (if hv : FreeDeMorgan.evalBool (vertexMap τ v) φ = true then _ else _) =
      if hv : FreeDeMorgan.evalBool v (CubeHom.eval τ φ) = true then _ else _
    have heval : FreeDeMorgan.evalBool v (CubeHom.eval τ φ) =
        FreeDeMorgan.evalBool (vertexMap τ v) φ :=
      CubeHom.evalBool_eval v τ φ
    by_cases hv : FreeDeMorgan.evalBool (vertexMap τ v) φ = true
    · have hv' : FreeDeMorgan.evalBool v (CubeHom.eval τ φ) = true := heval.trans hv
      simp only [hv, hv', ↓reduceDIte]
      have hre : (u.reindex τ).app (vertexHom v) ⊤ ((eval_vertexHom_eq_top_iff v _).mpr hv') =
          u.app (vertexHom (vertexMap τ v)) ⊤ ((eval_vertexHom_eq_top_iff _ φ).mpr hv) := by
        apply eq_of_heq
        refine HEq.trans (PartialTube.reindex_app_heq u τ (vertexHom v) ⊤ _) ?_
        exact u.app_heq (vertexHom_comp v τ) rfl _ _
      exact (congrArg (fun f : (Fin 0 → Bool) → Bool ↦ f Fin.elim0) hre).symm
    · have hv' : ¬FreeDeMorgan.evalBool v (CubeHom.eval τ φ) = true := by rwa [heval]
      rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv')]
      rfl
  transp _ φ _ a₀ := fun v ↦ if FreeDeMorgan.evalBool v φ then a₀ v else !(a₀ v)
  transp_eq _ φ _ a₀ hφ := by
    apply heq_of_eq
    funext v
    simp [hφ]
  subst_transp τ _ φ _ a₀ := by
    apply heq_of_eq
    funext v
    have hcast : ∀ {k : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (h : γ₁ = γ₂)
        (x : (nonRegularBoolDep Γ).obj γ₁),
        (nonRegularBoolDep Γ).castObj h x = x := fun h x ↦
      eq_of_heq ((nonRegularBoolDep Γ).castObj_heq h x)
    rw [hcast]
    dsimp only [nonRegularBoolDep]
    rw [CubeHom.evalBool_eval v τ φ]
    rfl

/-- `KanType.nonRegularBool` strictly violates regularity: transporting along a constant line
is not the identity (Section 2.3.2, `paper.md` line 197). -/
theorem nonRegularBool_not_regular :
    ∃ a : (nonRegularBool CubicalSet.terminal).obj (n := 0) PUnit.unit,
      (nonRegularBool CubicalSet.terminal).transport
        (CubicalSet.restrict (CubeHom.weaken 0) PUnit.unit) a ≠ a := by
  refine ⟨fun _ ↦ false, fun h ↦ ?_⟩
  have htr := (nonRegularBool CubicalSet.terminal).transport_eq_transp
    (CubicalSet.restrict (CubeHom.weaken 0) PUnit.unit) (fun _ : Fin 0 → Bool ↦ false)
  have h' := htr.symm.trans h
  have h0 := congrArg (fun f : (Fin 0 → Bool) → Bool ↦ f Fin.elim0) h'
  change (if FreeDeMorgan.evalBool Fin.elim0 (⊥ : FreeDeMorgan 0) then false else !false) = false
    at h0
  simp at h0

private def fillBoolHollowSquare {Γ : CubicalSet.{u}} {n : ℕ} {γ : Γ.obj (op ⟨n + 2⟩)}
    (sq : HollowSquare (nonRegularBoolDep Γ) γ) :
    FilledSquare (nonRegularBoolDep Γ) sq where
  val v :=
    if v (Fin.last n).castSucc then
      sq.r (Fin.snoc (fun k : Fin n ↦ v k.castSucc.castSucc) (v (Fin.last (n + 1))))
    else
      sq.l (Fin.snoc (fun k : Fin n ↦ v k.castSucc.castSucc) (v (Fin.last (n + 1))))
  atL := funext fun w ↦ by
    change (if vertexMap (CubeHom.faceL n) w (Fin.last n).castSucc then _ else _) = sq.l w
    rw [vertexMap_faceL]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
    exact congrArg sq.l (funext fun i ↦ by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp)
  atR := funext fun w ↦ by
    change (if vertexMap (CubeHom.faceR n) w (Fin.last n).castSucc then _ else _) = sq.r w
    rw [vertexMap_faceR]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
    exact congrArg sq.r (funext fun i ↦ by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp)
  atU := funext fun w ↦ by
    change (if vertexMap (CubeHom.faceU n) w (Fin.last n).castSucc then _ else _) = sq.u w
    rw [vertexMap_faceU]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    let w0 : Fin n → Bool := fun k ↦ w k.castSucc
    have hw : w = Fin.snoc w0 (w (Fin.last n)) := by
      funext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [w0]
    cases hb : w (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hl0 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.l_at0)
      have hu0 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.u_at0)
      change sq.l (vertexMap (CubeHom.inst0 n) w0) = sq.lu w0 at hl0
      change sq.u (vertexMap (CubeHom.inst0 n) w0) = sq.lu w0 at hu0
      rw [vertexMap_inst0] at hl0 hu0
      change sq.l (Fin.snoc w0 false) = sq.u w
      rw [hl0, ← hu0, hw, hb]
    · simp only [↓reduceIte]
      have hr0 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.r_at0)
      have hu1 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.u_at1)
      change sq.r (vertexMap (CubeHom.inst0 n) w0) = sq.ru w0 at hr0
      change sq.u (vertexMap (CubeHom.inst1 n) w0) = sq.ru w0 at hu1
      rw [vertexMap_inst0] at hr0
      rw [vertexMap_inst1] at hu1
      change sq.r (Fin.snoc w0 false) = sq.u w
      rw [hr0, ← hu1, hw, hb]
  atD := funext fun w ↦ by
    change (if vertexMap (CubeHom.faceD n) w (Fin.last n).castSucc then _ else _) = sq.d w
    rw [vertexMap_faceD]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    let w0 : Fin n → Bool := fun k ↦ w k.castSucc
    have hw : w = Fin.snoc w0 (w (Fin.last n)) := by
      funext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [w0]
    cases hb : w (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hl1 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.l_at1)
      have hd0 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.d_at0)
      change sq.l (vertexMap (CubeHom.inst1 n) w0) = sq.ld w0 at hl1
      change sq.d (vertexMap (CubeHom.inst0 n) w0) = sq.ld w0 at hd0
      rw [vertexMap_inst1] at hl1
      rw [vertexMap_inst0] at hd0
      change sq.l (Fin.snoc w0 true) = sq.d w
      rw [hl1, ← hd0, hw, hb]
    · simp only [↓reduceIte]
      have hr1 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.r_at1)
      have hd1 := congrArg (fun f : (Fin n → Bool) → Bool ↦ f w0) (eq_of_heq sq.d_at1)
      change sq.r (vertexMap (CubeHom.inst1 n) w0) = sq.rd w0 at hr1
      change sq.d (vertexMap (CubeHom.inst1 n) w0) = sq.rd w0 at hd1
      rw [vertexMap_inst1] at hr1 hd1
      change sq.r (Fin.snoc w0 true) = sq.d w
      rw [hr1, ← hd1, hw, hb]

private theorem vertexMap_lift2_penult {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (v : Fin (m + 2) → Bool) :
    vertexMap (CubeHom.lift2 σ) v (Fin.last n).castSucc = v (Fin.last m).castSucc := by
  change FreeDeMorgan.evalBool v ((CubeHom.lift2 σ).toFun (Fin.last n).castSucc) = _
  rw [← CubeHom.eval_var, CubeHom.lift2_eval_penult, FreeDeMorgan.evalBool_var]

private theorem vertexMap_lift2_last {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (v : Fin (m + 2) → Bool) :
    vertexMap (CubeHom.lift2 σ) v (Fin.last (n + 1)) = v (Fin.last (m + 1)) := by
  change FreeDeMorgan.evalBool v ((CubeHom.lift2 σ).toFun (Fin.last (n + 1))) = _
  rw [← CubeHom.eval_var, CubeHom.lift2_eval_last, FreeDeMorgan.evalBool_var]

private theorem vertexMap_lift_snoc {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (v : Fin (m + 2) → Bool) :
    vertexMap (CubeHom.lift σ)
      (Fin.snoc (fun k : Fin m ↦ v k.castSucc.castSucc) (v (Fin.last (m + 1)))) =
      Fin.snoc (fun k : Fin n ↦ vertexMap (CubeHom.lift2 σ) v k.castSucc.castSucc)
        (v (Fin.last (m + 1))) := by
  funext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · change FreeDeMorgan.evalBool _ ((CubeHom.lift σ).toFun (Fin.last n)) = _
    rw [← CubeHom.eval_var, CubeHom.lift_eval_last, FreeDeMorgan.evalBool_var, Fin.snoc_last,
      Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    let w : Fin (m + 1) → Bool :=
      Fin.snoc (fun j : Fin m ↦ v j.castSucc.castSucc) (v (Fin.last (m + 1)))
    have h1 : vertexMap (CubeHom.lift σ ≫ CubeHom.weaken n) w k =
        vertexMap (CubeHom.weaken m ≫ σ) w k := by
      rw [CubeHom.lift_comp_weaken]
    have h2 : vertexMap (CubeHom.lift2 σ ≫ CubeHom.weaken2 n) v k =
        vertexMap (CubeHom.weaken2 m ≫ σ) v k := by
      rw [CubeHom.lift2_comp_weaken2]
    rw [vertexMap_comp, vertexMap_weaken, vertexMap_comp, vertexMap_weaken] at h1
    rw [vertexMap_comp, vertexMap_weaken2, vertexMap_comp, vertexMap_weaken2] at h2
    have harg : (fun j : Fin m ↦ w j.castSucc) = fun j : Fin m ↦ v j.castSucc.castSucc := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ ↦ Bool) _ _ j
    rw [harg] at h1
    exact h1.trans h2.symm

/-- The non-regular Kan type `nonRegularBool Γ` satisfies heterogeneous `SqPFill` over
`Γ.timesI2`. -/
def nonRegularBool_sqPFill (Γ : CubicalSet.{u}) : SqPFill (nonRegularBoolDep Γ.timesI2) where
  fill sq := fillBoolHollowSquare sq
  natural {m n} σ {γ} sq := heq_of_eq (funext fun v ↦ by
    change (fillBoolHollowSquare sq).val (vertexMap (CubeHom.lift2 σ) v) =
      (fillBoolHollowSquare ((sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ))).val v
    dsimp only [fillBoolHollowSquare]
    rw [vertexMap_lift2_penult, vertexMap_lift2_last]
    have hl : ((sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ)).l =
        (nonRegularBoolDep Γ.timesI2).subst (CubeHom.lift σ) sq.l :=
      eq_of_heq (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HollowSquare.subst_l_heq σ sq))
    have hr : ((sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ)).r =
        (nonRegularBoolDep Γ.timesI2).subst (CubeHom.lift σ) sq.r :=
      eq_of_heq (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HollowSquare.subst_r_heq σ sq))
    cases v (Fin.last m).castSucc
    · simp only [Bool.false_eq_true, ↓reduceIte, hl]
      change sq.l _ = sq.l (vertexMap (CubeHom.lift σ) _)
      rw [vertexMap_lift_snoc]
    · simp only [↓reduceIte, hr]
      change sq.r _ = sq.r (vertexMap (CubeHom.lift σ) _)
      rw [vertexMap_lift_snoc])

private def homogToBoolHollow {Γ : CubicalSet.{u}} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (nonRegularBoolDep Γ) γ) :
    HollowSquare (nonRegularBoolDep Γ) (CubicalSet.restrict (CubeHom.weaken2 n) γ) where
  lu := sq.lu
  ru := sq.ru
  ld := sq.ld
  rd := sq.rd
  l := sq.l.val
  r := sq.r.val
  u := sq.u.val
  d := sq.d.val
  l_at0 := sq.l.at0
  l_at1 := sq.l.at1
  r_at0 := sq.r.at0
  r_at1 := sq.r.at1
  u_at0 := sq.u.at0
  u_at1 := sq.u.at1
  d_at0 := sq.d.at0
  d_at1 := sq.d.at1

/-- The non-regular Kan type `nonRegularBool Γ` satisfies homogeneous `SqFill`. -/
def nonRegularBool_sqFill (Γ : CubicalSet.{u}) : SqFill (nonRegularBoolDep Γ) where
  fill {n γ} sq :=
    let f := fillBoolHollowSquare (homogToBoolHollow sq)
    { val := f.val
      atL := heq_of_eq f.atL
      atR := heq_of_eq f.atR
      atU := heq_of_eq f.atU
      atD := heq_of_eq f.atD }
  natural {m n} σ {γ} sq := heq_of_eq (funext fun v ↦ by
    change (fillBoolHollowSquare (homogToBoolHollow sq)).val (vertexMap (CubeHom.lift2 σ) v) =
      (fillBoolHollowSquare (homogToBoolHollow (sq.subst σ))).val v
    dsimp only [fillBoolHollowSquare, homogToBoolHollow]
    rw [HomogHollowSquare.subst_l, HomogHollowSquare.subst_r,
      vertexMap_lift2_penult, vertexMap_lift2_last]
    have hl : (sq.l.subst σ).val = (nonRegularBoolDep Γ).subst (CubeHom.lift σ) sq.l.val :=
      eq_of_heq (Path.subst_val_heq σ sq.l)
    have hr : (sq.r.subst σ).val = (nonRegularBoolDep Γ).subst (CubeHom.lift σ) sq.r.val :=
      eq_of_heq (Path.subst_val_heq σ sq.r)
    cases v (Fin.last m).castSucc
    · simp only [Bool.false_eq_true, ↓reduceIte, hl]
      change sq.l.val _ = sq.l.val (vertexMap (CubeHom.lift σ) _)
      rw [vertexMap_lift_snoc]
    · simp only [↓reduceIte, hr]
      change sq.r.val _ = sq.r.val (vertexMap (CubeHom.lift σ) _)
      rw [vertexMap_lift_snoc])

/-- The non-regular Kan type `nonRegularBool Γ` satisfies `IsSet` (UIP) via Proposition 4.5. -/
def nonRegularBool_isSet (Γ : CubicalSet.{u}) : IsSet (nonRegularBoolDep Γ) :=
  sqFillToIsSet (nonRegularBool_sqFill Γ)

/-! ### Non-Degenerate Composite Joint Non-Vacuity Witnesses -/

/-- Constant Boolean semantic term in `nonRegularBool Γ`. -/
def nonRegularBoolConstTm (Γ : CubicalSet.{u}) (b : Bool) :
    DepPresheaf.Tm (nonRegularBool Γ).toDepPresheaf where
  app _ := fun _ ↦ b
  natural _ _ := rfl

/-- Joint non-vacuity witness for Theorem 4.7 (`sqFill_pi`): the dependent function type
`(n : ℕ) → Fin (n + 2)` in the set model satisfies `SqFill`. -/
def witness_sqFill_pi_depNatFin :
    SqFill (piDep (discreteDep CubicalSet.terminal ℕ)
      (depDiscreteDep CubicalSet.terminal (fun n : ℕ ↦ Fin (n + 2)))) :=
  sqFill_pi (depDiscrete_sqFill CubicalSet.terminal (fun n : ℕ ↦ Fin (n + 2)))

/-- Joint non-vacuity witness for Theorem 4.8 (`sqFill_sigma`): the dependent pair type
`Σ n : ℕ, Fin (n + 2)` satisfies `SqFill`. -/
def witness_sqFill_sigma_depNatFin :
    SqFill (sigmaDep (discreteDep CubicalSet.terminal ℕ)
      (depDiscrete CubicalSet.terminal (fun n : ℕ ↦ Fin (n + 2))).toDepPresheaf) :=
  sqFill_sigma (depDiscrete CubicalSet.terminal (fun n : ℕ ↦ Fin (n + 2)))
    (discrete_sqFill CubicalSet.terminal ℕ)
    (depDiscrete_sqFill CubicalSet.terminal (fun n : ℕ ↦ Fin (n + 2)))

/-- Joint non-vacuity witness for Theorem 4.10 (`sqFill_sum`): the coproduct of a non-regular
Kan type `nonRegularBool` and `ℕ` satisfies `SqFill`. -/
def witness_sqFill_sum_nonRegularNat :
    SqFill (sumDep (nonRegularBool CubicalSet.terminal).toDepPresheaf
      (discrete CubicalSet.terminal ℕ).toDepPresheaf) :=
  sqFill_sum (nonRegularBool CubicalSet.terminal) (discrete CubicalSet.terminal ℕ)
    (nonRegularBool_sqFill CubicalSet.terminal) (discrete_sqFill CubicalSet.terminal ℕ)

/-- Joint non-vacuity witness for Theorem 4.11 (`sqFill_path`): the path type between distinct
points `false` and `true` in the non-regular Kan type `nonRegularBool` satisfies `SqFill`. -/
def witness_sqFill_path_nonRegularBool :
    SqFill (pathDep (nonRegularBool CubicalSet.terminal).toDepPresheaf
      (nonRegularBoolConstTm CubicalSet.terminal false)
      (nonRegularBoolConstTm CubicalSet.terminal true)) :=
  sqFill_path (nonRegularBool CubicalSet.terminal) (nonRegularBool_sqFill CubicalSet.terminal)
    (nonRegularBoolConstTm CubicalSet.terminal false)
    (nonRegularBoolConstTm CubicalSet.terminal true)

/-- Joint non-vacuity witness for Theorem 4.13 (`sqPFill_pi`): the square of dependent function
types `(n : ℕ) → Fin (n + 2)` satisfies `SqPFill`. -/
def witness_sqPFill_pi_depNatFin :
    SqPFill (piDep (discrete CubicalSet.terminal.timesI2 ℕ).toDepPresheaf
      (depDiscrete CubicalSet.terminal.timesI2 (fun n : ℕ ↦ Fin (n + 2))).toDepPresheaf) :=
  sqPFill_pi (discrete CubicalSet.terminal.timesI2 ℕ)
    (depDiscrete CubicalSet.terminal.timesI2 (fun n : ℕ ↦ Fin (n + 2)))
    (depDiscrete_sqPFillFamily CubicalSet.terminal (fun n : ℕ ↦ Fin (n + 2)))

/-- Joint non-vacuity witness for Theorem 4.14 (`sqPFill_sigma`): the square of dependent pair
types `Σ n : ℕ, Fin (n + 2)` satisfies `SqPFill`. -/
def witness_sqPFill_sigma_depNatFin :
    SqPFill (sigmaDep (discreteDep CubicalSet.terminal.timesI2 ℕ)
      (depDiscreteDep CubicalSet.terminal.timesI2 (fun n : ℕ ↦ Fin (n + 2)))) :=
  sqPFill_sigma (discreteDep CubicalSet.terminal.timesI2 ℕ)
    (depDiscreteDep CubicalSet.terminal.timesI2 (fun n : ℕ ↦ Fin (n + 2)))
    (discrete_sqPFill CubicalSet.terminal ℕ)
    (depDiscrete_sqPFillFamily CubicalSet.terminal (fun n : ℕ ↦ Fin (n + 2)))

/-- Joint non-vacuity witness for Theorem 4.15 (`sqPFill_sum`): the square of coproduct types
`nonRegularBool ⊎ ℕ` satisfies `SqPFill`. -/
def witness_sqPFill_sum_nonRegularNat :
    SqPFill (sumDep (nonRegularBoolDep CubicalSet.terminal.timesI2)
      (discreteDep CubicalSet.terminal.timesI2 ℕ)) :=
  sqPFill_sum (nonRegularBoolDep CubicalSet.terminal.timesI2)
    (discreteDep CubicalSet.terminal.timesI2 ℕ)
    (nonRegularBool_sqPFill CubicalSet.terminal)
    (discrete_sqPFill CubicalSet.terminal ℕ)

/-- Joint non-vacuity witness for Theorem 4.16 (`sqPFill_path`): the square of path types between
`false` and `true` in the non-regular Kan type `nonRegularBool` satisfies `SqPFill`. -/
def witness_sqPFill_path_nonRegularBool :
    SqPFill (pathDep (nonRegularBool CubicalSet.terminal.timesI2).toDepPresheaf
      (nonRegularBoolConstTm CubicalSet.terminal.timesI2 false)
      (nonRegularBoolConstTm CubicalSet.terminal.timesI2 true)) :=
  sqPFill_path (nonRegularBool CubicalSet.terminal.timesI2)
    (nonRegularBoolConstTm CubicalSet.terminal.timesI2 false)
    (nonRegularBoolConstTm CubicalSet.terminal.timesI2 true)
    (nonRegularBool_sqPFill CubicalSet.terminal)

end Papers.arxiv_2511_21209
