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

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Types.Basic
public import Papers.arxiv_2511_21209.DeMorgan

/-!
# The De Morgan Cube Category and Cubical Presheaf Contexts

This module builds the De Morgan cube category `CubeCat` (dual to finitely generated free
De Morgan algebras, as in Cohen–Coquand–Huber–Mörtberg 2017) and its presheaf category
`CubicalSet := CubeCatᵒᵖ ⥤ Type u` together with dependent presheaves, context extensions,
and the canonical cube morphisms needed for Kan operations and square filling.

## Main definitions

* `Papers.arxiv_2511_21209.CubeCat`: objects are cube dimensions `n : ℕ`; morphisms
  `m ⟶ n` are De Morgan substitutions `Fin n → FreeDeMorgan m`.
* `Papers.arxiv_2511_21209.CubeHom.snoc`, `weaken`, `inst`, `lift`, `faceL`, `faceR`,
  `faceU`, `faceD`, `meetLast`, `joinLast`, `revLast`, `swapLast`, `coeLine`, `quadMap`:
  canonical cube substitutions and face/connection/coercion maps.
* `Papers.arxiv_2511_21209.CubicalSet`: presheaves `CubeCatᵒᵖ ⥤ Type u`.
* `Papers.arxiv_2511_21209.DepPresheaf`: dependent presheaves (semantic types prior to
  Kan structure) over a context `Γ : CubicalSet`, with context extension `ext`, sections
  `Tm`, and reindexing `reindex`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

/-- Objects of the De Morgan cube category, indexed by dimension `dim : ℕ`. -/
@[ext]
structure CubeCat : Type where
  /-- Number of interval dimension variables. -/
  dim : ℕ
  deriving DecidableEq

/-- A morphism `m ⟶ n` in `CubeCat` is a substitution `I^m → I^n`, represented by `n`
terms in `FreeDeMorgan m`. -/
@[ext]
structure CubeHom (m n : CubeCat) : Type where
  /-- Assignment of each target dimension variable to a term in `FreeDeMorgan m.dim`. -/
  toFun : Fin n.dim → FreeDeMorgan m.dim

namespace CubeHom

/-- Identity substitution in `CubeCat`. -/
def id (n : CubeCat) : CubeHom n n :=
  ⟨FreeDeMorgan.var⟩

/-- Composition of substitutions: `comp τ σ` first applies `τ` then `σ`. -/
def comp {k m n : CubeCat} (τ : CubeHom k m) (σ : CubeHom m n) : CubeHom k n :=
  ⟨fun i ↦ FreeDeMorgan.subst τ.toFun (σ.toFun i)⟩

end CubeHom

instance instSmallCategoryCubeCat : SmallCategory CubeCat where
  Hom := CubeHom
  id := CubeHom.id
  comp := CubeHom.comp
  id_comp _ := by
    apply CubeHom.ext
    funext i
    exact FreeDeMorgan.subst_id _
  comp_id _ := by
    apply CubeHom.ext
    funext i
    exact FreeDeMorgan.subst_var _ i
  assoc _ _ _ := by
    apply CubeHom.ext
    funext i
    exact (FreeDeMorgan.subst_comp _ _ _).symm

namespace CubeHom

/-- Evaluation of a `FreeDeMorgan n.dim` element along `σ : m ⟶ n`. -/
def eval {m n : CubeCat} (σ : m ⟶ n) (f : FreeDeMorgan n.dim) : FreeDeMorgan m.dim :=
  FreeDeMorgan.subst σ.toFun f

/-- Underlying function of `𝟙 n` is `FreeDeMorgan.var`. -/
@[simp]
theorem id_toFun (n : CubeCat) (i : Fin n.dim) :
    (𝟙 n : n ⟶ n).toFun i = FreeDeMorgan.var i := by rfl

/-- Underlying function of `τ ≫ σ`. -/
@[simp]
theorem comp_toFun {k m n : CubeCat} (τ : k ⟶ m) (σ : m ⟶ n) (i : Fin n.dim) :
    (τ ≫ σ).toFun i = eval τ (σ.toFun i) := by rfl

/-- Evaluating along `𝟙 n` is the identity. -/
@[simp]
theorem eval_id {n : CubeCat} (f : FreeDeMorgan n.dim) : eval (𝟙 n) f = f :=
  FreeDeMorgan.subst_id f

/-- Evaluating along `τ ≫ σ` is `eval τ (eval σ f)`. -/
@[simp]
theorem eval_comp {k m n : CubeCat} (τ : k ⟶ m) (σ : m ⟶ n) (f : FreeDeMorgan n.dim) :
    eval (τ ≫ σ) f = eval τ (eval σ f) :=
  (FreeDeMorgan.subst_comp τ.toFun σ.toFun f).symm

/-- `eval` preserves `⊥`. -/
@[simp]
theorem eval_bot {m n : CubeCat} (σ : m ⟶ n) : eval σ (⊥ : FreeDeMorgan n.dim) = ⊥ :=
  FreeDeMorgan.subst_bot σ.toFun

/-- `eval` preserves `⊤`. -/
@[simp]
theorem eval_top {m n : CubeCat} (σ : m ⟶ n) : eval σ (⊤ : FreeDeMorgan n.dim) = ⊤ :=
  FreeDeMorgan.subst_top σ.toFun

/-- `eval` preserves `⊔`. -/
@[simp]
theorem eval_sup {m n : CubeCat} (σ : m ⟶ n) (f g : FreeDeMorgan n.dim) :
    eval σ (f ⊔ g) = eval σ f ⊔ eval σ g :=
  FreeDeMorgan.subst_sup σ.toFun f g

/-- `eval` preserves `⊓`. -/
@[simp]
theorem eval_inf {m n : CubeCat} (σ : m ⟶ n) (f g : FreeDeMorgan n.dim) :
    eval σ (f ⊓ g) = eval σ f ⊓ eval σ g :=
  FreeDeMorgan.subst_inf σ.toFun f g

/-- `eval` preserves `ᶜ`. -/
@[simp]
theorem eval_compl {m n : CubeCat} (σ : m ⟶ n) (f : FreeDeMorgan n.dim) :
    eval σ fᶜ = (eval σ f)ᶜ :=
  FreeDeMorgan.subst_compl σ.toFun f

/-- `eval` maps `var i` to `σ.toFun i`. -/
theorem eval_var {m n : CubeCat} (σ : m ⟶ n) (i : Fin n.dim) :
    eval σ (FreeDeMorgan.var i) = σ.toFun i :=
  FreeDeMorgan.subst_var σ.toFun i

/-- `eval` preserves `dmCoe`. -/
@[simp]
theorem eval_dmCoe {m n : CubeCat} (σ : m ⟶ n) (k i₀ i₁ : FreeDeMorgan n.dim) :
    eval σ (dmCoe k i₀ i₁) = dmCoe (eval σ k) (eval σ i₀) (eval σ i₁) :=
  FreeDeMorgan.subst_dmCoe σ.toFun k i₀ i₁

/-- `FreeDeMorgan.evalBool` commutes with `CubeHom.eval`. -/
theorem evalBool_eval {m n : CubeCat} (v : Fin m.dim → Bool) (σ : m ⟶ n)
    (f : FreeDeMorgan n.dim) :
    FreeDeMorgan.evalBool v (eval σ f) =
      FreeDeMorgan.evalBool (fun k ↦ FreeDeMorgan.evalBool v (σ.toFun k)) f :=
  FreeDeMorgan.evalBool_subst v σ.toFun f

/-- Extend a substitution `σ : CubeCat.mk m ⟶ CubeCat.mk n` by assigning the fresh last
dimension to `r`. -/
def snoc {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    CubeCat.mk m ⟶ CubeCat.mk (n + 1) :=
  ⟨Fin.snoc σ.toFun r⟩

/-- Value of `snoc σ r` on an old index `i.castSucc`. -/
@[simp]
theorem snoc_toFun_castSucc {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (i : Fin n) : (snoc σ r).toFun i.castSucc = σ.toFun i := by
  exact Fin.snoc_castSucc (α := fun _ ↦ FreeDeMorgan m) r σ.toFun i

/-- Value of `snoc σ r` on the last index `Fin.last n`. -/
@[simp]
theorem snoc_toFun_last {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    (snoc σ r).toFun (Fin.last n) = r := by
  exact Fin.snoc_last (α := fun _ ↦ FreeDeMorgan m) r σ.toFun

/-- Composition distributes over `snoc`. -/
@[simp]
theorem comp_snoc {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    τ ≫ snoc σ r = snoc (τ ≫ σ) (eval τ r) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [comp_toFun, snoc_toFun_last]
  · simp only [comp_toFun, snoc_toFun_castSucc]

/-- Dropping the fresh last variable (`I^{n+1} → I^n`). -/
def weaken (n : ℕ) : CubeCat.mk (n + 1) ⟶ CubeCat.mk n :=
  ⟨fun i ↦ FreeDeMorgan.var i.castSucc⟩

/-- Underlying map of `weaken n`. -/
@[simp]
theorem weaken_toFun (n : ℕ) (i : Fin n) :
    (weaken n).toFun i = FreeDeMorgan.var i.castSucc := by rfl

/-- `snoc σ r ≫ weaken n = σ`. -/
@[simp]
theorem snoc_comp_weaken {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    snoc σ r ≫ weaken n = σ := by
  apply CubeHom.ext
  funext i
  simp only [comp_toFun, weaken_toFun, eval_var, snoc_toFun_castSucc]

/-- Weakening a formula preserves `= ⊤` identically. -/
theorem weaken_eval_eq_top_iff {n : ℕ} (φ : FreeDeMorgan n) :
    eval (weaken n) φ = ⊤ ↔ φ = ⊤ := by
  rw [FreeDeMorgan.eq_top_iff, FreeDeMorgan.eq_top_iff]
  have hpush : FreeDeMorgan.pushVal (weaken n).toFun (FreeDeMorgan.botVal (n + 1)) =
      FreeDeMorgan.botVal n := by
    funext ⟨i, b⟩
    cases b
    · simp only [FreeDeMorgan.pushVal_false, weaken_toFun, FreeDeMorgan.var_apply,
        FreeDeMorgan.botVal_apply]
    · simp only [FreeDeMorgan.pushVal_true, weaken_toFun, FreeDeMorgan.var_compl_apply,
        FreeDeMorgan.botVal_apply]
  simp only [eval, FreeDeMorgan.subst_apply, hpush]

/-- Instantiating the last variable to `r : FreeDeMorgan n`. -/
def inst {n : ℕ} (r : FreeDeMorgan n) : CubeCat.mk n ⟶ CubeCat.mk (n + 1) :=
  snoc (𝟙 (CubeCat.mk n)) r

/-- Instantiating the last variable to `⊥` (`0`). -/
abbrev inst0 (n : ℕ) : CubeCat.mk n ⟶ CubeCat.mk (n + 1) := inst (⊥ : FreeDeMorgan n)

/-- Instantiating the last variable to `⊤` (`1`). -/
abbrev inst1 (n : ℕ) : CubeCat.mk n ⟶ CubeCat.mk (n + 1) := inst (⊤ : FreeDeMorgan n)

/-- `inst0 n = snoc (𝟙 (CubeCat.mk n)) ⊥`. -/
theorem inst0_eq_snoc (n : ℕ) : inst0 n = snoc (𝟙 (CubeCat.mk n)) ⊥ := by rfl

/-- `inst1 n = snoc (𝟙 (CubeCat.mk n)) ⊤`. -/
theorem inst1_eq_snoc (n : ℕ) : inst1 n = snoc (𝟙 (CubeCat.mk n)) ⊤ := by rfl

/-- `inst r ≫ weaken n = 𝟙 (CubeCat.mk n)`. -/
@[simp]
theorem inst_comp_weaken {n : ℕ} (r : FreeDeMorgan n) :
    inst r ≫ weaken n = 𝟙 (CubeCat.mk n) :=
  snoc_comp_weaken (𝟙 (CubeCat.mk n)) r

/-- `σ ≫ inst r = snoc σ (eval σ r)`. -/
@[simp]
theorem comp_inst {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan n) :
    σ ≫ inst r = snoc σ (eval σ r) := by
  rw [inst, comp_snoc, Category.comp_id]

/-- `σ ≫ inst0 n = snoc σ ⊥`. -/
theorem comp_inst0 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    σ ≫ inst0 n = snoc σ ⊥ := by
  rw [inst0, comp_inst, eval_bot]

/-- `σ ≫ inst1 n = snoc σ ⊤`. -/
theorem comp_inst1 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    σ ≫ inst1 n = snoc σ ⊤ := by
  rw [inst1, comp_inst, eval_top]

/-- Evaluating `var (Fin.last n)` along `inst r` yields `r`. -/
@[simp]
theorem inst_eval_last {n : ℕ} (r : FreeDeMorgan n) :
    eval (inst r) (FreeDeMorgan.var (Fin.last n)) = r := by
  rw [eval_var, inst, snoc_toFun_last]

/-- Evaluating a weakened formula along `inst r` recovers the formula. -/
@[simp]
theorem inst_eval_weaken {n : ℕ} (r : FreeDeMorgan n) (f : FreeDeMorgan n) :
    eval (inst r) (eval (weaken n) f) = f := by
  rw [← eval_comp, inst_comp_weaken, eval_id]

/-- Functorial lifting of `σ : CubeCat.mk m ⟶ CubeCat.mk n` across one extra interval
variable. -/
def lift {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    CubeCat.mk (m + 1) ⟶ CubeCat.mk (n + 1) :=
  snoc (weaken m ≫ σ) (FreeDeMorgan.var (Fin.last m))

/-- `lift (𝟙 (CubeCat.mk n)) = 𝟙 (CubeCat.mk (n + 1))`. -/
@[simp]
theorem lift_id (n : ℕ) : lift (𝟙 (CubeCat.mk n)) = 𝟙 (CubeCat.mk (n + 1)) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [lift, snoc_toFun_last, id_toFun]
  · simp only [lift, snoc_toFun_castSucc, Category.comp_id, weaken_toFun, id_toFun]

/-- `lift` preserves composition. -/
@[simp]
theorem lift_comp {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift (τ ≫ σ) = lift τ ≫ lift σ := by
  conv_rhs => rw [lift, lift]
  rw [comp_snoc, ← Category.assoc, snoc_comp_weaken, Category.assoc, eval_var, snoc_toFun_last]
  rfl

/-- `lift σ ≫ weaken n = weaken m ≫ σ`. -/
@[simp]
theorem lift_comp_weaken {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift σ ≫ weaken n = weaken m ≫ σ :=
  snoc_comp_weaken _ _

/-- `snoc τ r ≫ lift σ = snoc (τ ≫ σ) r`. -/
@[simp]
theorem snoc_comp_lift {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m) (r : FreeDeMorgan k)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    snoc τ r ≫ lift σ = snoc (τ ≫ σ) r := by
  rw [lift, comp_snoc, ← Category.assoc, snoc_comp_weaken, eval_var, snoc_toFun_last]

/-- `inst r ≫ lift σ = snoc σ r`. -/
@[simp]
theorem inst_comp_lift {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    inst r ≫ lift σ = snoc σ r := by
  rw [inst, snoc_comp_lift, Category.id_comp]

/-- `inst0 m ≫ lift σ = snoc σ ⊥`. -/
theorem inst0_comp_lift {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    inst0 m ≫ lift σ = snoc σ ⊥ :=
  inst_comp_lift σ ⊥

/-- `inst1 m ≫ lift σ = snoc σ ⊤`. -/
theorem inst1_comp_lift {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    inst1 m ≫ lift σ = snoc σ ⊤ :=
  inst_comp_lift σ ⊤

/-- `lift σ` evaluated on the fresh last variable is the fresh last variable. -/
@[simp]
theorem lift_eval_last {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    eval (lift σ) (FreeDeMorgan.var (Fin.last n)) = FreeDeMorgan.var (Fin.last m) := by
  rw [eval_var, lift, snoc_toFun_last]

/-- `lift σ` commutes with `weaken` on formulas. -/
@[simp]
theorem lift_eval_weaken {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (f : FreeDeMorgan n) :
    eval (lift σ) (eval (weaken n) f) = eval (weaken m) (eval σ f) := by
  rw [← eval_comp, lift_comp_weaken, eval_comp]

/-- Extending a substitution by two fresh coordinates `(r, s)`. -/
def snoc2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    CubeCat.mk m ⟶ CubeCat.mk (n + 2) :=
  snoc (snoc σ r) s

/-- Dropping the last two dimension variables (`I^{n+2} → I^n`). -/
def weaken2 (n : ℕ) : CubeCat.mk (n + 2) ⟶ CubeCat.mk n :=
  weaken (n + 1) ≫ weaken n

/-- Lifting `σ` across two fresh interval variables. -/
def lift2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    CubeCat.mk (m + 2) ⟶ CubeCat.mk (n + 2) :=
  lift (lift σ)

/-- `lift2 σ` equals `lift (lift σ)`. -/
theorem lift2_eq {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 σ = lift (lift σ) := by rfl

/-- Instantiating the last two dimension variables to `(r, s)`. -/
def inst2 {n : ℕ} (r s : FreeDeMorgan n) : CubeCat.mk n ⟶ CubeCat.mk (n + 2) :=
  snoc2 (𝟙 (CubeCat.mk n)) r s

/-- Composition distributes over `snoc2`. -/
@[simp]
theorem comp_snoc2 {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    τ ≫ snoc2 σ r s = snoc2 (τ ≫ σ) (eval τ r) (eval τ s) := by
  rw [snoc2, comp_snoc, comp_snoc, snoc2]

/-- `snoc2 σ r s ≫ weaken2 n = σ`. -/
@[simp]
theorem snoc2_comp_weaken2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    snoc2 σ r s ≫ weaken2 n = σ := by
  rw [snoc2, weaken2, ← Category.assoc, snoc_comp_weaken, snoc_comp_weaken]

/-- `lift2 (𝟙 (CubeCat.mk n)) = 𝟙 (CubeCat.mk (n + 2))`. -/
@[simp]
theorem lift2_id (n : ℕ) : lift2 (𝟙 (CubeCat.mk n)) = 𝟙 (CubeCat.mk (n + 2)) := by
  rw [lift2, lift_id, lift_id]

/-- `lift2` preserves composition. -/
@[simp]
theorem lift2_comp {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 (τ ≫ σ) = lift2 τ ≫ lift2 σ := by
  rw [lift2, lift_comp, lift_comp, lift2, lift2]

/-- `snoc2 τ r s ≫ lift2 σ = snoc2 (τ ≫ σ) r s`. -/
@[simp]
theorem snoc2_comp_lift2 {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m) (r s : FreeDeMorgan k)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    snoc2 τ r s ≫ lift2 σ = snoc2 (τ ≫ σ) r s := by
  rw [snoc2, lift2, snoc_comp_lift, snoc_comp_lift, snoc2]

/-- `lift2 σ ≫ weaken2 n = weaken2 m ≫ σ`. -/
@[simp]
theorem lift2_comp_weaken2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 σ ≫ weaken2 n = weaken2 m ≫ σ := by
  rw [lift2, weaken2, ← Category.assoc, lift_comp_weaken, Category.assoc, lift_comp_weaken,
    ← Category.assoc, weaken2]

/-- Evaluating the second-to-last variable under `snoc2 σ r s` yields `r`. -/
@[simp]
theorem snoc2_eval_penult {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    eval (snoc2 σ r s) (FreeDeMorgan.var (Fin.last n).castSucc) = r := by
  rw [eval_var, snoc2, snoc_toFun_castSucc, snoc_toFun_last]

/-- Evaluating the last variable under `snoc2 σ r s` yields `s`. -/
@[simp]
theorem snoc2_eval_last {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    eval (snoc2 σ r s) (FreeDeMorgan.var (Fin.last (n + 1))) = s := by
  rw [eval_var, snoc2, snoc_toFun_last]

/-- Evaluating the second-to-last variable under `lift2 σ` yields the second-to-last variable. -/
@[simp]
theorem lift2_eval_penult {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    eval (lift2 σ) (FreeDeMorgan.var (Fin.last n).castSucc) =
      FreeDeMorgan.var (Fin.last m).castSucc := by
  rw [eval_var, lift2, lift, snoc_toFun_castSucc, comp_toFun, lift, snoc_toFun_last, eval_var,
    weaken_toFun]

/-- Evaluating the last variable under `lift2 σ` yields the last variable. -/
@[simp]
theorem lift2_eval_last {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    eval (lift2 σ) (FreeDeMorgan.var (Fin.last (n + 1))) = FreeDeMorgan.var (Fin.last (m + 1)) := by
  rw [lift2, lift_eval_last]

/-- `lift2 σ` commutes with `weaken2` on formulas. -/
@[simp]
theorem lift2_eval_weaken2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (f : FreeDeMorgan n) :
    eval (lift2 σ) (eval (weaken2 n) f) = eval (weaken2 m) (eval σ f) := by
  rw [← eval_comp, lift2_comp_weaken2, eval_comp]

/-- Left boundary inclusion of a square `(i = 0, j = t)`. -/
def faceL (n : ℕ) : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken n) ⊥ (FreeDeMorgan.var (Fin.last n))

/-- Right boundary inclusion of a square `(i = 1, j = t)`. -/
def faceR (n : ℕ) : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken n) ⊤ (FreeDeMorgan.var (Fin.last n))

/-- Upper boundary inclusion of a square `(i = t, j = 0)`. -/
def faceU (n : ℕ) : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken n) (FreeDeMorgan.var (Fin.last n)) ⊥

/-- Lower boundary inclusion of a square `(i = t, j = 1)`. -/
def faceD (n : ℕ) : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken n) (FreeDeMorgan.var (Fin.last n)) ⊤

/-- Naturality of `faceL` with `lift` and `lift2`. -/
@[simp]
theorem faceL_comp_lift2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    faceL m ≫ lift2 σ = lift σ ≫ faceL n := by
  rw [faceL, faceL, snoc2_comp_lift2, comp_snoc2, lift_comp_weaken, eval_bot, lift_eval_last]

/-- Naturality of `faceR` with `lift` and `lift2`. -/
@[simp]
theorem faceR_comp_lift2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    faceR m ≫ lift2 σ = lift σ ≫ faceR n := by
  rw [faceR, faceR, snoc2_comp_lift2, comp_snoc2, lift_comp_weaken, eval_top, lift_eval_last]

/-- Naturality of `faceU` with `lift` and `lift2`. -/
@[simp]
theorem faceU_comp_lift2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    faceU m ≫ lift2 σ = lift σ ≫ faceU n := by
  rw [faceU, faceU, snoc2_comp_lift2, comp_snoc2, lift_comp_weaken, eval_bot, lift_eval_last]

/-- Naturality of `faceD` with `lift` and `lift2`. -/
@[simp]
theorem faceD_comp_lift2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    faceD m ≫ lift2 σ = lift σ ≫ faceD n := by
  rw [faceD, faceD, snoc2_comp_lift2, comp_snoc2, lift_comp_weaken, eval_top, lift_eval_last]

/-- Top-left corner `(0, 0)` from `faceL`. -/
@[simp]
theorem inst0_comp_faceL (n : ℕ) : inst0 n ≫ faceL n = inst2 (⊥ : FreeDeMorgan n) ⊥ := by
  rw [faceL, inst2, comp_snoc2, inst_comp_weaken, eval_bot, inst_eval_last]

/-- Bottom-left corner `(0, 1)` from `faceL`. -/
@[simp]
theorem inst1_comp_faceL (n : ℕ) : inst1 n ≫ faceL n = inst2 (⊥ : FreeDeMorgan n) ⊤ := by
  rw [faceL, inst2, comp_snoc2, inst_comp_weaken, eval_bot, inst_eval_last]

/-- Top-right corner `(1, 0)` from `faceR`. -/
@[simp]
theorem inst0_comp_faceR (n : ℕ) : inst0 n ≫ faceR n = inst2 (⊤ : FreeDeMorgan n) ⊥ := by
  rw [faceR, inst2, comp_snoc2, inst_comp_weaken, eval_top, inst_eval_last]

/-- Bottom-right corner `(1, 1)` from `faceR`. -/
@[simp]
theorem inst1_comp_faceR (n : ℕ) : inst1 n ≫ faceR n = inst2 (⊤ : FreeDeMorgan n) ⊤ := by
  rw [faceR, inst2, comp_snoc2, inst_comp_weaken, eval_top, inst_eval_last]

/-- Top-left corner `(0, 0)` from `faceU`. -/
@[simp]
theorem inst0_comp_faceU (n : ℕ) : inst0 n ≫ faceU n = inst2 (⊥ : FreeDeMorgan n) ⊥ := by
  rw [faceU, inst2, comp_snoc2, inst_comp_weaken, eval_bot, inst_eval_last]

/-- Top-right corner `(1, 0)` from `faceU`. -/
@[simp]
theorem inst1_comp_faceU (n : ℕ) : inst1 n ≫ faceU n = inst2 (⊤ : FreeDeMorgan n) ⊥ := by
  rw [faceU, inst2, comp_snoc2, inst_comp_weaken, eval_bot, inst_eval_last]

/-- Bottom-left corner `(0, 1)` from `faceD`. -/
@[simp]
theorem inst0_comp_faceD (n : ℕ) : inst0 n ≫ faceD n = inst2 (⊥ : FreeDeMorgan n) ⊤ := by
  rw [faceD, inst2, comp_snoc2, inst_comp_weaken, eval_top, inst_eval_last]

/-- Bottom-right corner `(1, 1)` from `faceD`. -/
@[simp]
theorem inst1_comp_faceD (n : ℕ) : inst1 n ≫ faceD n = inst2 (⊤ : FreeDeMorgan n) ⊤ := by
  rw [faceD, inst2, comp_snoc2, inst_comp_weaken, eval_top, inst_eval_last]

/-- Connection map `(γ, i, j) ↦ (γ, i ∧ j)` used in `transpFill` (Proposition 2.1) and `J`. -/
def meetLast (n : ℕ) : CubeCat.mk (n + 2) ⟶ CubeCat.mk (n + 1) :=
  snoc (weaken2 n)
    (FreeDeMorgan.var (Fin.last n).castSucc ⊓ FreeDeMorgan.var (Fin.last (n + 1)))

/-- Connection map `(γ, i, j) ↦ (γ, i ∨ j)` used in heterogeneous composition `comp`. -/
def joinLast (n : ℕ) : CubeCat.mk (n + 2) ⟶ CubeCat.mk (n + 1) :=
  snoc (weaken2 n)
    (FreeDeMorgan.var (Fin.last n).castSucc ⊔ FreeDeMorgan.var (Fin.last (n + 1)))

/-- Reversal map `(γ, i) ↦ (γ, ~i)` used in path symmetry and backwards transport. -/
def revLast (n : ℕ) : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 1) :=
  snoc (weaken n) (FreeDeMorgan.var (Fin.last n))ᶜ

/-- Coordinate swap `(γ, i, j) ↦ (γ, j, i)` (Remark 4.4). -/
def swapLast (n : ℕ) : CubeCat.mk (n + 2) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken2 n) (FreeDeMorgan.var (Fin.last (n + 1)))
    (FreeDeMorgan.var (Fin.last n).castSucc)

/-- Horizontal reversal `(γ, i, j) ↦ (γ, ~i, j)` (Remark 4.4). -/
def revX (n : ℕ) : CubeCat.mk (n + 2) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken2 n) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ
    (FreeDeMorgan.var (Fin.last (n + 1)))

/-- Vertical reversal `(γ, i, j) ↦ (γ, i, ~j)` (Remark 4.4). -/
def revY (n : ℕ) : CubeCat.mk (n + 2) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken2 n) (FreeDeMorgan.var (Fin.last n).castSucc)
    (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ

/-- Evaluating `meetLast` on `snoc2 σ r s` yields `snoc σ (r ⊓ s)`. -/
@[simp]
theorem snoc2_comp_meetLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    snoc2 σ r s ≫ meetLast n = snoc σ (r ⊓ s) := by
  rw [meetLast, comp_snoc, snoc2_comp_weaken2, eval_inf, snoc2_eval_penult, snoc2_eval_last]

/-- Evaluating `joinLast` on `snoc2 σ r s` yields `snoc σ (r ⊔ s)`. -/
@[simp]
theorem snoc2_comp_joinLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    snoc2 σ r s ≫ joinLast n = snoc σ (r ⊔ s) := by
  rw [joinLast, comp_snoc, snoc2_comp_weaken2, eval_sup, snoc2_eval_penult, snoc2_eval_last]

/-- Evaluating `revLast` on `snoc σ r` yields `snoc σ rᶜ`. -/
@[simp]
theorem snoc_comp_revLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    snoc σ r ≫ revLast n = snoc σ rᶜ := by
  rw [revLast, comp_snoc, snoc_comp_weaken, eval_compl, eval_var, snoc_toFun_last]

/-- `revLast` is an involution. -/
@[simp]
theorem revLast_comp_revLast (n : ℕ) : revLast n ≫ revLast n = 𝟙 (CubeCat.mk (n + 1)) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [revLast, comp_snoc, snoc_comp_weaken, snoc_toFun_last, eval_compl, eval_var,
      snoc_toFun_last, DeMorganAlgebra.compl_compl, id_toFun]
  · rw [revLast, comp_snoc, snoc_comp_weaken, snoc_toFun_castSucc, weaken_toFun, id_toFun]

/-- Evaluating `swapLast` on `snoc2 σ r s` yields `snoc2 σ s r`. -/
@[simp]
theorem snoc2_comp_swapLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    snoc2 σ r s ≫ swapLast n = snoc2 σ s r := by
  rw [swapLast, comp_snoc2, snoc2_comp_weaken2, snoc2_eval_last, snoc2_eval_penult]

/-- `swapLast` is an involution. -/
@[simp]
theorem swapLast_comp_swapLast (n : ℕ) : swapLast n ≫ swapLast n = 𝟙 (CubeCat.mk (n + 2)) := by
  conv_lhs => arg 1; rw [swapLast]
  rw [snoc2_comp_swapLast]
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
  · rw [snoc2, snoc_toFun_last, id_toFun]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_last, id_toFun]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_castSucc, weaken2, comp_toFun, weaken_toFun,
      eval_var, weaken_toFun, id_toFun]

/-- Naturality of `meetLast` under `lift2` / `lift`. -/
@[simp]
theorem lift2_comp_meetLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 σ ≫ meetLast n = meetLast m ≫ lift σ := by
  rw [meetLast, meetLast, comp_snoc, lift2_comp_weaken2, snoc_comp_lift, eval_inf,
    lift2_eval_penult, lift2_eval_last]

/-- Naturality of `joinLast` under `lift2` / `lift`. -/
@[simp]
theorem lift2_comp_joinLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 σ ≫ joinLast n = joinLast m ≫ lift σ := by
  rw [joinLast, joinLast, comp_snoc, lift2_comp_weaken2, snoc_comp_lift, eval_sup,
    lift2_eval_penult, lift2_eval_last]

/-- Naturality of `revLast` under `lift`. -/
@[simp]
theorem lift_comp_revLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift σ ≫ revLast n = revLast m ≫ lift σ := by
  rw [revLast, revLast, comp_snoc, lift_comp_weaken, snoc_comp_lift, eval_compl, lift_eval_last]

/-- Naturality of `swapLast` under `lift2`. -/
@[simp]
theorem lift2_comp_swapLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 σ ≫ swapLast n = swapLast m ≫ lift2 σ := by
  rw [swapLast, swapLast, comp_snoc2, lift2_comp_weaken2, snoc2_comp_lift2, lift2_eval_last,
    lift2_eval_penult]

/-- Naturality of `revX` under `lift2`. -/
@[simp]
theorem lift2_comp_revX {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 σ ≫ revX n = revX m ≫ lift2 σ := by
  rw [revX, revX, comp_snoc2, lift2_comp_weaken2, snoc2_comp_lift2, eval_compl,
    lift2_eval_penult, lift2_eval_last]

/-- Naturality of `revY` under `lift2`. -/
@[simp]
theorem lift2_comp_revY {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift2 σ ≫ revY n = revY m ≫ lift2 σ := by
  rw [revY, revY, comp_snoc2, lift2_comp_weaken2, snoc2_comp_lift2, eval_compl,
    lift2_eval_penult, lift2_eval_last]

/-- Evaluating `revX` on `snoc2 σ r s` yields `snoc2 σ rᶜ s`. -/
@[simp]
theorem snoc2_comp_revX {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    snoc2 σ r s ≫ revX n = snoc2 σ rᶜ s := by
  rw [revX, comp_snoc2, snoc2_comp_weaken2, eval_compl, snoc2_eval_penult, snoc2_eval_last]

/-- Evaluating `revY` on `snoc2 σ r s` yields `snoc2 σ r sᶜ`. -/
@[simp]
theorem snoc2_comp_revY {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    snoc2 σ r s ≫ revY n = snoc2 σ r sᶜ := by
  rw [revY, comp_snoc2, snoc2_comp_weaken2, eval_compl, snoc2_eval_penult, snoc2_eval_last]

/-- `revX` is an involution. -/
@[simp]
theorem revX_comp_revX (n : ℕ) : revX n ≫ revX n = 𝟙 (CubeCat.mk (n + 2)) := by
  conv_lhs => arg 1; rw [revX]
  rw [snoc2_comp_revX, DeMorganAlgebra.compl_compl]
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
  · rw [snoc2, snoc_toFun_last, id_toFun]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_last, id_toFun]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_castSucc, weaken2, comp_toFun, weaken_toFun,
      eval_var, weaken_toFun, id_toFun]

/-- `revY` is an involution. -/
@[simp]
theorem revY_comp_revY (n : ℕ) : revY n ≫ revY n = 𝟙 (CubeCat.mk (n + 2)) := by
  conv_lhs => arg 1; rw [revY]
  rw [snoc2_comp_revY, DeMorganAlgebra.compl_compl]
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
  · rw [snoc2, snoc_toFun_last, id_toFun]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_last, id_toFun]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_castSucc, weaken2, comp_toFun, weaken_toFun,
      eval_var, weaken_toFun, id_toFun]

/-- Path morphism `(γ, k) ↦ (γ, dmCoe k i₀ i₁, dmCoe k j₀ j₁)` inside a square
(Lemma 4.9). -/
def coeLine {n : ℕ} (i₀ j₀ i₁ j₁ : FreeDeMorgan n) : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken n)
    (dmCoe (FreeDeMorgan.var (Fin.last n)) (eval (weaken n) i₀) (eval (weaken n) i₁))
    (dmCoe (FreeDeMorgan.var (Fin.last n)) (eval (weaken n) j₀) (eval (weaken n) j₁))

/-- At `k = ⊥`, `coeLine i₀ j₀ i₁ j₁` hits `(i₀, j₀)` (Lemma 4.9). -/
@[simp]
theorem inst0_comp_coeLine {n : ℕ} (i₀ j₀ i₁ j₁ : FreeDeMorgan n) :
    inst0 n ≫ coeLine i₀ j₀ i₁ j₁ = inst2 i₀ j₀ := by
  rw [coeLine, inst2, comp_snoc2, inst_comp_weaken, eval_dmCoe, eval_dmCoe, inst_eval_last,
    inst_eval_weaken, inst_eval_weaken, inst_eval_weaken, inst_eval_weaken, dmCoe_bot, dmCoe_bot]

/-- At `k = ⊤`, `coeLine i₀ j₀ i₁ j₁` hits `(i₁, j₁)` (Lemma 4.9). -/
@[simp]
theorem inst1_comp_coeLine {n : ℕ} (i₀ j₀ i₁ j₁ : FreeDeMorgan n) :
    inst1 n ≫ coeLine i₀ j₀ i₁ j₁ = inst2 i₁ j₁ := by
  rw [coeLine, inst2, comp_snoc2, inst_comp_weaken, eval_dmCoe, eval_dmCoe, inst_eval_last,
    inst_eval_weaken, inst_eval_weaken, inst_eval_weaken, inst_eval_weaken, dmCoe_top, dmCoe_top]

/-- When endpoints coincide, `coeLine i j i j` is definitionally constant (Appendix A.1). -/
@[simp]
theorem coeLine_self {n : ℕ} (i j : FreeDeMorgan n) :
    coeLine i j i j = weaken n ≫ inst2 i j := by
  rw [coeLine, inst2, comp_snoc2, Category.comp_id, dmCoe_self, dmCoe_self]

/-- Naturality of `coeLine` under substitution `σ`. -/
theorem lift_comp_coeLine {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (i₀ j₀ i₁ j₁ : FreeDeMorgan n) :
    lift σ ≫ coeLine i₀ j₀ i₁ j₁ =
      coeLine (eval σ i₀) (eval σ j₀) (eval σ i₁) (eval σ j₁) ≫ lift2 σ := by
  rw [coeLine, coeLine, comp_snoc2, lift_comp_weaken, eval_dmCoe, eval_dmCoe, lift_eval_last,
    lift_eval_weaken, lift_eval_weaken, lift_eval_weaken, lift_eval_weaken, snoc2_comp_lift2]

/-- Bilinear `dmCoe`-interpolated quadrilateral map `(γ, s, t) ↦ (γ, coordI s t, coordJ s t)`
used in `QuadFill` (Lemma 4.17). -/
def quadMap {n : ℕ} (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubeCat.mk (n + 2) ⟶ CubeCat.mk (n + 2) :=
  snoc2 (weaken2 n)
    (dmCoe (FreeDeMorgan.var (Fin.last n).castSucc)
      (dmCoe (FreeDeMorgan.var (Fin.last (n + 1))) (eval (weaken2 n) i_lu) (eval (weaken2 n) i_ld))
      (dmCoe (FreeDeMorgan.var (Fin.last (n + 1))) (eval (weaken2 n) i_ru) (eval (weaken2 n) i_rd)))
    (dmCoe (FreeDeMorgan.var (Fin.last n).castSucc)
      (dmCoe (FreeDeMorgan.var (Fin.last (n + 1))) (eval (weaken2 n) j_lu) (eval (weaken2 n) j_ld))
      (dmCoe (FreeDeMorgan.var (Fin.last (n + 1))) (eval (weaken2 n) j_ru) (eval (weaken2 n) j_rd)))

/-- Left edge (`s = 0`) of `quadMap` is `coeLine i_lu j_lu i_ld j_ld`. -/
@[simp]
theorem faceL_comp_quadMap {n : ℕ} (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    faceL n ≫ quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      coeLine i_lu j_lu i_ld j_ld := by
  rw [quadMap, faceL, coeLine, comp_snoc2, snoc2_comp_weaken2]
  congr 1 <;>
    rw [eval_dmCoe, eval_dmCoe, eval_dmCoe, snoc2_eval_penult, snoc2_eval_last, dmCoe_bot,
      ← eval_comp, ← eval_comp, snoc2_comp_weaken2]

/-- Right edge (`s = 1`) of `quadMap` is `coeLine i_ru j_ru i_rd j_rd`. -/
@[simp]
theorem faceR_comp_quadMap {n : ℕ} (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    faceR n ≫ quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      coeLine i_ru j_ru i_rd j_rd := by
  rw [quadMap, faceR, coeLine, comp_snoc2, snoc2_comp_weaken2]
  congr 1 <;>
    rw [eval_dmCoe, eval_dmCoe, eval_dmCoe, snoc2_eval_penult, snoc2_eval_last, dmCoe_top,
      ← eval_comp, ← eval_comp, snoc2_comp_weaken2]

/-- Upper edge (`t = 0`) of `quadMap` is `coeLine i_lu j_lu i_ru j_ru`. -/
@[simp]
theorem faceU_comp_quadMap {n : ℕ} (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    faceU n ≫ quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      coeLine i_lu j_lu i_ru j_ru := by
  rw [quadMap, faceU, coeLine, comp_snoc2, snoc2_comp_weaken2]
  congr 1 <;>
    rw [eval_dmCoe, eval_dmCoe, eval_dmCoe, snoc2_eval_penult, snoc2_eval_last, dmCoe_bot,
      dmCoe_bot, ← eval_comp, ← eval_comp, snoc2_comp_weaken2]

/-- Lower edge (`t = 1`) of `quadMap` is `coeLine i_ld j_ld i_rd j_rd`. -/
@[simp]
theorem faceD_comp_quadMap {n : ℕ} (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    faceD n ≫ quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      coeLine i_ld j_ld i_rd j_rd := by
  rw [quadMap, faceD, coeLine, comp_snoc2, snoc2_comp_weaken2]
  congr 1 <;>
    rw [eval_dmCoe, eval_dmCoe, eval_dmCoe, snoc2_eval_penult, snoc2_eval_last, dmCoe_top,
      dmCoe_top, ← eval_comp, ← eval_comp, snoc2_comp_weaken2]

/-- Naturality of `quadMap` under `lift2`. -/
theorem lift2_comp_quadMap {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    lift2 σ ≫ quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      quadMap (eval σ i_lu) (eval σ j_lu) (eval σ i_ru) (eval σ j_ru)
        (eval σ i_ld) (eval σ j_ld) (eval σ i_rd) (eval σ j_rd) ≫ lift2 σ := by
  rw [quadMap, quadMap, comp_snoc2, lift2_comp_weaken2, snoc2_comp_lift2]
  congr 1 <;>
    rw [eval_dmCoe, eval_dmCoe, eval_dmCoe, lift2_eval_penult, lift2_eval_last,
      lift2_eval_weaken2, lift2_eval_weaken2, lift2_eval_weaken2, lift2_eval_weaken2]

/-- `quadMap` preserves base context coordinates. -/
@[simp]
theorem quadMap_comp_weaken2 {n : ℕ}
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ≫ weaken2 n = weaken2 n := by
  rw [quadMap, snoc2_comp_weaken2]

/-- When vertical corners coincide, `quadMap` factors through `weaken (n + 1)` and `coeLine`. -/
theorem quadMap_const_vert {n : ℕ} (i₀ j₀ i₁ j₁ : FreeDeMorgan n) :
    quadMap i₀ j₀ i₁ j₁ i₀ j₀ i₁ j₁ = weaken (n + 1) ≫ coeLine i₀ j₀ i₁ j₁ := by
  rw [quadMap, coeLine, comp_snoc2, dmCoe_self, dmCoe_self, dmCoe_self, dmCoe_self]
  congr 1
  · rw [eval_dmCoe, eval_var, weaken_toFun, ← eval_comp, ← eval_comp, weaken2]
  · rw [eval_dmCoe, eval_var, weaken_toFun, ← eval_comp, ← eval_comp, weaken2]

/-- When all four corners coincide, `quadMap` collapses to `weaken2 n ≫ inst2 i j`. -/
@[simp]
theorem quadMap_const {n : ℕ} (i j : FreeDeMorgan n) :
    quadMap i j i j i j i j = weaken2 n ≫ inst2 i j := by
  rw [quadMap_const_vert, coeLine_self, ← Category.assoc, ← weaken2]

/-- Restricting `meetLast n` to `j = ⊤` yields the identity on `CubeCat.mk (n + 1)`. -/
@[simp]
theorem inst1_comp_meetLast (n : ℕ) :
    inst1 (n + 1) ≫ meetLast n = 𝟙 (CubeCat.mk (n + 1)) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [meetLast, comp_snoc, snoc_toFun_last, eval_inf, eval_var, eval_var, inst1, inst,
      snoc_toFun_castSucc, snoc_toFun_last, id_toFun, inf_top_eq]
  · rw [meetLast, comp_snoc, snoc_toFun_castSucc, weaken2, ← Category.assoc,
      inst_comp_weaken, Category.id_comp, weaken_toFun, id_toFun]

/-- Restricting `meetLast n` to `j = ⊥` collapses the last coordinate to `⊥`. -/
@[simp]
theorem inst0_comp_meetLast (n : ℕ) :
    inst0 (n + 1) ≫ meetLast n = weaken n ≫ inst0 n := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [meetLast, comp_snoc, snoc_toFun_last, eval_inf, eval_var, eval_var, inst0, inst,
      snoc_toFun_castSucc, snoc_toFun_last, inf_bot_eq, comp_inst, snoc_toFun_last, eval_bot]
  · rw [meetLast, comp_snoc, snoc_toFun_castSucc, weaken2, ← Category.assoc,
      inst_comp_weaken, Category.id_comp, comp_inst, snoc_toFun_castSucc]

/-- Restricting `meetLast n` to `i = ⊥` collapses the last coordinate to `⊥`. -/
@[simp]
theorem lift_inst0_comp_meetLast (n : ℕ) :
    lift (inst0 n) ≫ meetLast n = weaken n ≫ inst0 n := by
  rw [meetLast, comp_snoc, weaken2, ← Category.assoc, lift_comp_weaken, Category.assoc,
    inst_comp_weaken, Category.comp_id, eval_inf, lift_eval_last, eval_var, lift,
    snoc_toFun_castSucc, comp_toFun, inst0, inst, snoc_toFun_last, eval_bot, bot_inf_eq,
    comp_snoc, Category.comp_id, eval_bot]

/-- Restricting `meetLast n` to `i = ⊤` yields the identity on `CubeCat.mk (n + 1)`. -/
@[simp]
theorem lift_inst1_comp_meetLast (n : ℕ) :
    lift (inst1 n) ≫ meetLast n = 𝟙 (CubeCat.mk (n + 1)) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [meetLast, comp_snoc, snoc_toFun_last, eval_inf, lift_eval_last, eval_var, lift,
      snoc_toFun_castSucc, comp_toFun, inst1, inst, snoc_toFun_last, eval_top, top_inf_eq, id_toFun]
  · rw [meetLast, comp_snoc, snoc_toFun_castSucc, weaken2, ← Category.assoc,
      lift_comp_weaken, Category.assoc, inst_comp_weaken, Category.comp_id, weaken_toFun, id_toFun]

/-- Restricting `joinLast n` to `j = ⊤` collapses the last coordinate to `⊤`. -/
@[simp]
theorem inst1_comp_joinLast (n : ℕ) :
    inst1 (n + 1) ≫ joinLast n = weaken n ≫ inst1 n := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [joinLast, comp_snoc, snoc_toFun_last, eval_sup, eval_var, eval_var, inst1, inst,
      snoc_toFun_castSucc, snoc_toFun_last, sup_top_eq, comp_inst, snoc_toFun_last, eval_top]
  · rw [joinLast, comp_snoc, snoc_toFun_castSucc, weaken2, ← Category.assoc,
      inst_comp_weaken, Category.id_comp, comp_inst, snoc_toFun_castSucc]

/-- Restricting `joinLast n` to `j = ⊥` yields the identity on `CubeCat.mk (n + 1)`. -/
@[simp]
theorem inst0_comp_joinLast (n : ℕ) :
    inst0 (n + 1) ≫ joinLast n = 𝟙 (CubeCat.mk (n + 1)) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [joinLast, comp_snoc, snoc_toFun_last, eval_sup, eval_var, eval_var, inst0, inst,
      snoc_toFun_castSucc, snoc_toFun_last, id_toFun, sup_bot_eq]
  · rw [joinLast, comp_snoc, snoc_toFun_castSucc, weaken2, ← Category.assoc,
      inst_comp_weaken, Category.id_comp, weaken_toFun, id_toFun]

/-- `snoc (snoc σ r) s` equals `snoc2 σ r s`. -/
theorem snoc_snoc_eq_snoc2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    snoc (snoc σ r) s = snoc2 σ r s := by rfl

/-- Restricting `lift (snoc σ r) ≫ joinLast n` to `k = ⊥` yields `snoc σ r`. -/
@[simp]
theorem inst0_lift_snoc_joinLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (r : FreeDeMorgan m) :
    inst0 m ≫ lift (snoc σ r) ≫ joinLast n = snoc σ r := by
  rw [← Category.assoc, inst_comp_lift, snoc_snoc_eq_snoc2, snoc2_comp_joinLast, sup_bot_eq]

/-- Restricting `lift (snoc σ r) ≫ joinLast n` to `k = ⊤` yields `snoc σ ⊤`. -/
@[simp]
theorem inst1_lift_snoc_joinLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (r : FreeDeMorgan m) :
    inst1 m ≫ lift (snoc σ r) ≫ joinLast n = snoc σ ⊤ := by
  rw [← Category.assoc, inst_comp_lift, snoc_snoc_eq_snoc2, snoc2_comp_joinLast, sup_top_eq]

/-- `lift (snoc σ ⊥) ≫ joinLast n = lift σ`. -/
@[simp]
theorem lift_snoc_bot_joinLast {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    lift (snoc σ ⊥) ≫ joinLast n = lift σ := by
  rw [joinLast, comp_snoc, weaken2, ← Category.assoc, lift_comp_weaken, Category.assoc,
    snoc_comp_weaken, eval_sup, lift_eval_last, eval_var, lift, snoc_toFun_castSucc, comp_toFun,
    snoc_toFun_last, eval_bot, bot_sup_eq]
  rfl

/-- `inst0 n ≫ revLast n = inst1 n`. -/
@[simp]
theorem inst0_comp_revLast (n : ℕ) : inst0 n ≫ revLast n = inst1 n := by
  rw [inst0, inst, snoc_comp_revLast, DeMorganAlgebra.compl_bot]
  rfl

/-- `inst1 n ≫ revLast n = inst0 n`. -/
@[simp]
theorem inst1_comp_revLast (n : ℕ) : inst1 n ≫ revLast n = inst0 n := by
  rw [inst1, inst, snoc_comp_revLast, DeMorganAlgebra.compl_top]
  rfl

/-- `revLast n ≫ weaken n = weaken n`. -/
@[simp]
theorem revLast_comp_weaken (n : ℕ) : revLast n ≫ weaken n = weaken n := by
  rw [revLast, snoc_comp_weaken]

/-- Splitting a morphism `σ : CubeCat.mk m ⟶ CubeCat.mk (n + 1)` into `snoc (σ ≫ weaken n) last`. -/
theorem eq_snoc_weaken {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 1)) :
    σ = snoc (σ ≫ weaken n) (σ.toFun (Fin.last n)) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [snoc_toFun_last]
  · rw [snoc_toFun_castSucc, comp_toFun, weaken_toFun, eval_var]

/-- Splitting a morphism `σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)` into `snoc2`. -/
theorem eq_snoc2_weaken2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) :
    σ = snoc2 (σ ≫ weaken2 n)
      (σ.toFun (Fin.last n).castSucc) (σ.toFun (Fin.last (n + 1))) := by
  apply CubeHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
  · rw [snoc2, snoc_toFun_last]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_last]
  · rw [snoc2, snoc_toFun_castSucc, snoc_toFun_castSucc, comp_toFun, weaken2, comp_toFun,
      weaken_toFun, eval_var, weaken_toFun, eval_var]

/-- `weaken2 n = weaken (n + 1) ≫ weaken n`. -/
theorem weaken2_eq (n : ℕ) : weaken2 n = weaken (n + 1) ≫ weaken n := by rfl

/-- `inst2 r s = snoc2 (𝟙 (CubeCat.mk n)) r s`. -/
theorem inst2_eq_snoc2 {n : ℕ} (r s : FreeDeMorgan n) :
    inst2 r s = snoc2 (𝟙 (CubeCat.mk n)) r s := by rfl

/-- `faceL n` coincides with `lift (inst0 n)`. -/
theorem faceL_eq_lift_inst0 (n : ℕ) : faceL n = lift (inst0 n) := by
  rw [faceL, lift, snoc2, comp_inst, eval_bot]

/-- `faceR n` coincides with `lift (inst1 n)`. -/
theorem faceR_eq_lift_inst1 (n : ℕ) : faceR n = lift (inst1 n) := by
  rw [faceR, lift, snoc2, comp_inst, eval_top]

/-- `faceU n` coincides with `inst0 (n + 1)`. -/
theorem faceU_eq_inst0 (n : ℕ) : faceU n = inst0 (n + 1) := by
  rw [faceU, snoc2, inst0_eq_snoc]
  have h := eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
  rw [Category.id_comp, id_toFun] at h
  rw [← h]

/-- `faceD n` coincides with `inst1 (n + 1)`. -/
theorem faceD_eq_inst1 (n : ℕ) : faceD n = inst1 (n + 1) := by
  rw [faceD, snoc2, inst1_eq_snoc]
  have h := eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
  rw [Category.id_comp, id_toFun] at h
  rw [← h]

/-- `faceL n ≫ weaken2 n = weaken n`. -/
@[simp]
theorem faceL_comp_weaken2 (n : ℕ) : faceL n ≫ weaken2 n = weaken n := by
  rw [faceL, snoc2_comp_weaken2]

/-- `faceR n ≫ weaken2 n = weaken n`. -/
@[simp]
theorem faceR_comp_weaken2 (n : ℕ) : faceR n ≫ weaken2 n = weaken n := by
  rw [faceR, snoc2_comp_weaken2]

/-- `faceU n ≫ weaken2 n = weaken n`. -/
@[simp]
theorem faceU_comp_weaken2 (n : ℕ) : faceU n ≫ weaken2 n = weaken n := by
  rw [faceU, snoc2_comp_weaken2]

/-- `faceD n ≫ weaken2 n = weaken n`. -/
@[simp]
theorem faceD_comp_weaken2 (n : ℕ) : faceD n ≫ weaken2 n = weaken n := by
  rw [faceD, snoc2_comp_weaken2]

/-- `inst2 r s ≫ weaken2 n = 𝟙 (CubeCat.mk n)`. -/
@[simp]
theorem inst2_comp_weaken2 {n : ℕ} (r s : FreeDeMorgan n) :
    inst2 r s ≫ weaken2 n = 𝟙 (CubeCat.mk n) := by
  rw [inst2, snoc2_comp_weaken2]

/-- `inst2 r s ≫ lift2 σ = snoc2 σ r s`. -/
@[simp]
theorem inst2_comp_lift2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) :
    inst2 r s ≫ lift2 σ = snoc2 σ r s := by
  rw [inst2, snoc2_comp_lift2, Category.id_comp]

/-- `σ ≫ inst2 r s = snoc2 σ (eval σ r) (eval σ s)`. -/
@[simp]
theorem comp_inst2 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan n) :
    σ ≫ inst2 r s = snoc2 σ (eval σ r) (eval σ s) := by
  rw [inst2, comp_snoc2, Category.comp_id]

/-- `snoc σ s ≫ faceL n = snoc2 σ ⊥ s`. -/
@[simp]
theorem snoc_comp_faceL {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (s : FreeDeMorgan m) :
    snoc σ s ≫ faceL n = snoc2 σ ⊥ s := by
  rw [faceL, comp_snoc2, snoc_comp_weaken, eval_bot, eval_var, snoc_toFun_last]

/-- `snoc σ s ≫ faceR n = snoc2 σ ⊤ s`. -/
@[simp]
theorem snoc_comp_faceR {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (s : FreeDeMorgan m) :
    snoc σ s ≫ faceR n = snoc2 σ ⊤ s := by
  rw [faceR, comp_snoc2, snoc_comp_weaken, eval_top, eval_var, snoc_toFun_last]

/-- `snoc σ s ≫ faceU n = snoc2 σ s ⊥`. -/
@[simp]
theorem snoc_comp_faceU {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (s : FreeDeMorgan m) :
    snoc σ s ≫ faceU n = snoc2 σ s ⊥ := by
  rw [faceU, comp_snoc2, snoc_comp_weaken, eval_bot, eval_var, snoc_toFun_last]

/-- `snoc σ s ≫ faceD n = snoc2 σ s ⊤`. -/
@[simp]
theorem snoc_comp_faceD {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (s : FreeDeMorgan m) :
    snoc σ s ≫ faceD n = snoc2 σ s ⊤ := by
  rw [faceD, comp_snoc2, snoc_comp_weaken, eval_top, eval_var, snoc_toFun_last]

/-- Evaluating the penultimate variable along `faceL n` yields `⊥`. -/
@[simp]
theorem faceL_eval_penult (n : ℕ) :
    eval (faceL n) (FreeDeMorgan.var (Fin.last n).castSucc) = ⊥ := by
  rw [faceL, snoc2_eval_penult]

/-- Evaluating the last variable along `faceL n` yields `var (Fin.last n)`. -/
@[simp]
theorem faceL_eval_last (n : ℕ) :
    eval (faceL n) (FreeDeMorgan.var (Fin.last (n + 1))) = FreeDeMorgan.var (Fin.last n) := by
  rw [faceL, snoc2_eval_last]

/-- Evaluating the penultimate variable along `faceR n` yields `⊤`. -/
@[simp]
theorem faceR_eval_penult (n : ℕ) :
    eval (faceR n) (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
  rw [faceR, snoc2_eval_penult]

/-- Evaluating the last variable along `faceR n` yields `var (Fin.last n)`. -/
@[simp]
theorem faceR_eval_last (n : ℕ) :
    eval (faceR n) (FreeDeMorgan.var (Fin.last (n + 1))) = FreeDeMorgan.var (Fin.last n) := by
  rw [faceR, snoc2_eval_last]

/-- Evaluating the penultimate variable along `faceU n` yields `var (Fin.last n)`. -/
@[simp]
theorem faceU_eval_penult (n : ℕ) :
    eval (faceU n) (FreeDeMorgan.var (Fin.last n).castSucc) = FreeDeMorgan.var (Fin.last n) := by
  rw [faceU, snoc2_eval_penult]

/-- Evaluating the last variable along `faceU n` yields `⊥`. -/
@[simp]
theorem faceU_eval_last (n : ℕ) :
    eval (faceU n) (FreeDeMorgan.var (Fin.last (n + 1))) = ⊥ := by
  rw [faceU, snoc2_eval_last]

/-- Evaluating the penultimate variable along `faceD n` yields `var (Fin.last n)`. -/
@[simp]
theorem faceD_eval_penult (n : ℕ) :
    eval (faceD n) (FreeDeMorgan.var (Fin.last n).castSucc) = FreeDeMorgan.var (Fin.last n) := by
  rw [faceD, snoc2_eval_penult]

/-- Evaluating the last variable along `faceD n` yields `⊤`. -/
@[simp]
theorem faceD_eval_last (n : ℕ) :
    eval (faceD n) (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
  rw [faceD, snoc2_eval_last]

/-- Swapping coordinates exchanges `faceL` and `faceU`. -/
@[simp]
theorem faceL_comp_swapLast (n : ℕ) : faceL n ≫ swapLast n = faceU n := by
  rw [faceL, faceU, snoc2_comp_swapLast]

/-- Swapping coordinates exchanges `faceR` and `faceD`. -/
@[simp]
theorem faceR_comp_swapLast (n : ℕ) : faceR n ≫ swapLast n = faceD n := by
  rw [faceR, faceD, snoc2_comp_swapLast]

/-- Swapping coordinates exchanges `faceU` and `faceL`. -/
@[simp]
theorem faceU_comp_swapLast (n : ℕ) : faceU n ≫ swapLast n = faceL n := by
  rw [faceU, faceL, snoc2_comp_swapLast]

/-- Swapping coordinates exchanges `faceD` and `faceR`. -/
@[simp]
theorem faceD_comp_swapLast (n : ℕ) : faceD n ≫ swapLast n = faceR n := by
  rw [faceD, faceR, snoc2_comp_swapLast]

/-- Horizontal reversal exchanges `faceL` and `faceR`. -/
@[simp]
theorem faceL_comp_revX (n : ℕ) : faceL n ≫ revX n = faceR n := by
  rw [faceL, faceR, snoc2_comp_revX, DeMorganAlgebra.compl_bot]

/-- Horizontal reversal exchanges `faceR` and `faceL`. -/
@[simp]
theorem faceR_comp_revX (n : ℕ) : faceR n ≫ revX n = faceL n := by
  rw [faceR, faceL, snoc2_comp_revX, DeMorganAlgebra.compl_top]

/-- Horizontal reversal reverses `faceU`. -/
@[simp]
theorem faceU_comp_revX (n : ℕ) : faceU n ≫ revX n = revLast n ≫ faceU n := by
  rw [faceU, snoc2_comp_revX, revLast, comp_snoc2, snoc_comp_weaken, eval_var, snoc_toFun_last,
    eval_bot]

/-- Horizontal reversal reverses `faceD`. -/
@[simp]
theorem faceD_comp_revX (n : ℕ) : faceD n ≫ revX n = revLast n ≫ faceD n := by
  rw [faceD, snoc2_comp_revX, revLast, comp_snoc2, snoc_comp_weaken, eval_var, snoc_toFun_last,
    eval_top]

/-- Vertical reversal reverses `faceL`. -/
@[simp]
theorem faceL_comp_revY (n : ℕ) : faceL n ≫ revY n = revLast n ≫ faceL n := by
  rw [faceL, snoc2_comp_revY, revLast, comp_snoc2, snoc_comp_weaken, eval_bot, eval_var,
    snoc_toFun_last]

/-- Vertical reversal reverses `faceR`. -/
@[simp]
theorem faceR_comp_revY (n : ℕ) : faceR n ≫ revY n = revLast n ≫ faceR n := by
  rw [faceR, snoc2_comp_revY, revLast, comp_snoc2, snoc_comp_weaken, eval_top, eval_var,
    snoc_toFun_last]

/-- Vertical reversal exchanges `faceU` and `faceD`. -/
@[simp]
theorem faceU_comp_revY (n : ℕ) : faceU n ≫ revY n = faceD n := by
  rw [faceU, faceD, snoc2_comp_revY, DeMorganAlgebra.compl_bot]

/-- Vertical reversal exchanges `faceD` and `faceU`. -/
@[simp]
theorem faceD_comp_revY (n : ℕ) : faceD n ≫ revY n = faceU n := by
  rw [faceD, faceU, snoc2_comp_revY, DeMorganAlgebra.compl_top]

/-- `swapLast n ≫ weaken2 n = weaken2 n`. -/
@[simp]
theorem swapLast_comp_weaken2 (n : ℕ) : swapLast n ≫ weaken2 n = weaken2 n := by
  rw [swapLast, snoc2_comp_weaken2]

/-- `revX n ≫ weaken2 n = weaken2 n`. -/
@[simp]
theorem revX_comp_weaken2 (n : ℕ) : revX n ≫ weaken2 n = weaken2 n := by
  rw [revX, snoc2_comp_weaken2]

/-- `revY n ≫ weaken2 n = weaken2 n`. -/
@[simp]
theorem revY_comp_weaken2 (n : ℕ) : revY n ≫ weaken2 n = weaken2 n := by
  rw [revY, snoc2_comp_weaken2]

/-- Evaluating `lift2 (weaken2 n)` at the diagonal `(i, j)` recovers `𝟙 (CubeCat.mk (n + 2))`. -/
theorem inst2_diag_comp_lift2_weaken2 (n : ℕ) :
    inst2 (FreeDeMorgan.var (Fin.last n).castSucc) (FreeDeMorgan.var (Fin.last (n + 1))) ≫
      lift2 (weaken2 n) = 𝟙 (CubeCat.mk (n + 2)) := by
  rw [inst2_comp_lift2]
  have h := eq_snoc2_weaken2 (𝟙 (CubeCat.mk (n + 2)))
  rw [Category.id_comp, id_toFun, id_toFun] at h
  exact h.symm

/-- Square boundary formula `(i = 0 ∨ i = 1) ∨ (j = 0 ∨ j = 1)` at dimension `n + 2`. -/
@[expose]
def sqBoundary (n : ℕ) : FreeDeMorgan (n + 2) :=
  ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) ⊔
    ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1)))

/-- `lift2 τ` preserves `sqBoundary`. -/
@[simp]
theorem lift2_eval_sqBoundary {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n) :
    eval (lift2 τ) (sqBoundary n) = sqBoundary m := by
  rw [sqBoundary, sqBoundary, eval_sup, eval_sup, eval_sup, eval_compl, eval_compl,
    lift2_eval_penult, lift2_eval_last]

/-- Evaluating `sqBoundary n` along a cube morphism `σ` distributes over the four boundary
disjuncts. -/
theorem eval_sqBoundary {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) :
    eval σ (sqBoundary n) =
      (eval σ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
        eval σ (FreeDeMorgan.var (Fin.last n).castSucc)) ⊔
      (eval σ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
        eval σ (FreeDeMorgan.var (Fin.last (n + 1)))) := by
  rw [sqBoundary, eval_sup, eval_sup, eval_sup]

end CubeHom

/-! ### Cubical Sets, Contexts, and Dependent Presheaves -/

universe u v

/-- A De Morgan cubical set is a presheaf `CubeCatᵒᵖ ⥤ Type u`. -/
abbrev CubicalSet : Type (u + 1) := CubeCatᵒᵖ ⥤ Type u

namespace CubicalSet

/-- Restriction of an `n`-cube `γ : Γ.obj (op ⟨n⟩)` along `σ : CubeCat.mk m ⟶ CubeCat.mk n`. -/
@[expose]
def restrict {Γ : CubicalSet.{u}} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (γ : Γ.obj (op ⟨n⟩)) : Γ.obj (op ⟨m⟩) :=
  Γ.map σ.op γ

/-- Restricting along the identity is the identity. -/
@[simp]
theorem restrict_id {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) :
    restrict (𝟙 (CubeCat.mk n)) γ = γ := by
  simp only [restrict, op_id, Γ.map_id]
  rfl

/-- Restricting along a composition `τ ≫ σ` restricts by `σ` then `τ`. -/
@[simp]
theorem restrict_comp {Γ : CubicalSet.{u}} {k m n : ℕ}
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (γ : Γ.obj (op ⟨n⟩)) :
    restrict (τ ≫ σ) γ = restrict τ (restrict σ γ) := by
  simp only [restrict, op_comp, Γ.map_comp]
  rfl

/-- The terminal cubical set (empty context). -/
@[expose]
def terminal : CubicalSet.{u} where
  obj _ := PUnit
  map _ := TypeCat.ofHom fun _ ↦ PUnit.unit

/-- Extending a context `Γ` by one interval coordinate `Γ × 𝕀`. -/
@[expose]
def timesI (Γ : CubicalSet.{u}) : CubicalSet.{u} where
  obj n := Γ.obj n × ULift.{u} (FreeDeMorgan (unop n).dim)
  map f := TypeCat.ofHom fun p ↦ (Γ.map f p.1, ULift.up (CubeHom.eval f.unop p.2.down))
  map_id n := by
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, r⟩ ↦ ?_))
    apply Prod.ext
    · change (Γ.map (𝟙 n)) γ = γ
      rw [Γ.map_id]; rfl
    · change ULift.up (CubeHom.eval (𝟙 n).unop r.down) = r
      rw [unop_id, CubeHom.eval_id]
  map_comp f g := by
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, r⟩ ↦ ?_))
    apply Prod.ext
    · change (Γ.map (f ≫ g)) γ = (Γ.map g) ((Γ.map f) γ)
      rw [Γ.map_comp]; rfl
    · change ULift.up (CubeHom.eval (f ≫ g).unop r.down) =
        ULift.up (CubeHom.eval g.unop (CubeHom.eval f.unop r.down))
      rw [unop_comp, CubeHom.eval_comp]

/-- Extending a context `Γ` by two interval coordinates `Γ × 𝕀 × 𝕀` (for squares of types). -/
@[expose]
def timesI2 (Γ : CubicalSet.{u}) : CubicalSet.{u} where
  obj n := Γ.obj n × ULift.{u} (FreeDeMorgan (unop n).dim × FreeDeMorgan (unop n).dim)
  map f := TypeCat.ofHom fun p ↦
    (Γ.map f p.1, ULift.up (CubeHom.eval f.unop p.2.down.1, CubeHom.eval f.unop p.2.down.2))
  map_id n := by
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, ⟨r, s⟩⟩ ↦ ?_))
    apply Prod.ext
    · change (Γ.map (𝟙 n)) γ = γ
      rw [Γ.map_id]; rfl
    · change ULift.up (CubeHom.eval (𝟙 n).unop r, CubeHom.eval (𝟙 n).unop s) = ULift.up (r, s)
      rw [unop_id, CubeHom.eval_id, CubeHom.eval_id]
  map_comp f g := by
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, ⟨r, s⟩⟩ ↦ ?_))
    apply Prod.ext
    · change (Γ.map (f ≫ g)) γ = (Γ.map g) ((Γ.map f) γ)
      rw [Γ.map_comp]; rfl
    · change ULift.up (CubeHom.eval (f ≫ g).unop r, CubeHom.eval (f ≫ g).unop s) =
        ULift.up (CubeHom.eval g.unop (CubeHom.eval f.unop r),
          CubeHom.eval g.unop (CubeHom.eval f.unop s))
      rw [unop_comp, CubeHom.eval_comp, CubeHom.eval_comp]

/-- Canonical square in `Γ × 𝕀 × 𝕀` over `γ : Γ.obj (op ⟨n⟩)`:
`(γ[weaken2], var_n, var_{n+1})`. -/
@[expose] def sqCtx {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) :
    Γ.timesI2.obj (op ⟨n + 2⟩) :=
  (restrict (CubeHom.weaken2 n) γ,
    ULift.up (FreeDeMorgan.var (Fin.last n).castSucc, FreeDeMorgan.var (Fin.last (n + 1))))

/-- Restriction on `timesI2` acts componentwise. -/
@[simp]
theorem restrict_timesI2 {Γ : CubicalSet.{u}} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (r s : FreeDeMorgan n) :
    restrict (Γ := Γ.timesI2) σ (γ, ULift.up (r, s)) =
      (restrict σ γ, ULift.up (CubeHom.eval σ r, CubeHom.eval σ s)) := by rfl

/-- Naturality of `sqCtx` under substitution `σ`. -/
theorem map_lift2_sqCtx {Γ : CubicalSet.{u}} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) :
    restrict (Γ := Γ.timesI2) (CubeHom.lift2 σ) (sqCtx γ) = sqCtx (restrict σ γ) := by
  rw [sqCtx, sqCtx, restrict_timesI2, ← restrict_comp, ← restrict_comp,
    CubeHom.lift2_comp_weaken2, CubeHom.lift2_eval_penult, CubeHom.lift2_eval_last]

/-- Restricting `sqCtx γ` along `snoc2 σ r s` evaluates the square coordinates to `(r, s)`. -/
theorem map_snoc2_sqCtx {Γ : CubicalSet.{u}} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r s : FreeDeMorgan m) (γ : Γ.obj (op ⟨n⟩)) :
    restrict (Γ := Γ.timesI2) (CubeHom.snoc2 σ r s) (sqCtx γ) =
      (restrict σ γ, ULift.up (r, s)) := by
  rw [sqCtx, restrict_timesI2, ← restrict_comp, CubeHom.snoc2_comp_weaken2,
    CubeHom.snoc2_eval_penult, CubeHom.snoc2_eval_last]

/-- Projection morphism `Γ × 𝕀 × 𝕀 ⟶ Γ`. -/
@[expose] def timesI2Fst (Γ : CubicalSet.{u}) : Γ.timesI2 ⟶ Γ where
  app _ := TypeCat.ofHom fun p ↦ p.1
  naturality _ _ _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ ↦ rfl))

end CubicalSet

/-- A dependent presheaf over a context `Γ : CubicalSet.{u}`, representing a semantic type
family prior to equipping it with Kan operations. -/
structure DepPresheaf (Γ : CubicalSet.{u}) : Type (max u (v + 1)) where
  /-- Fiber over a stage-`n` context element `γ`. -/
  obj : ∀ {n : ℕ}, Γ.obj (op ⟨n⟩) → Type v
  /-- Contravariant reindexing along a cube morphism `σ : CubeCat.mk m ⟶ CubeCat.mk n`. -/
  subst : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)},
    obj γ → obj (CubicalSet.restrict σ γ)
  /-- Identity law for `subst`. -/
  subst_id : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (a : obj γ),
    subst (𝟙 (CubeCat.mk n)) a ≍ a
  /-- Composition law for `subst`. -/
  subst_comp : ∀ {k m n : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (a : obj γ),
    subst (τ ≫ σ) a ≍ subst τ (subst σ a)

namespace DepPresheaf

/-- Heterogeneous congruence of `DepPresheaf.subst` along equal morphisms and contexts. -/
theorem subst_heq {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    {m n : ℕ} {σ₁ σ₂ : CubeCat.mk m ⟶ CubeCat.mk n} (hσ : σ₁ = σ₂)
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂) :
    A.subst σ₁ a₁ ≍ A.subst σ₂ a₂ := by
  subst hσ; subst hγ; cases ha; exact HEq.rfl

/-- Applying naturality of a morphism of cubical sets at a context element. -/
theorem natTrans_naturality_apply {Δ Γ : CubicalSet.{u}} (f : Δ ⟶ Γ)
    {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (δ : Δ.obj (op ⟨n⟩)) :
    f.app (op ⟨m⟩) (CubicalSet.restrict σ δ) = CubicalSet.restrict σ (f.app (op ⟨n⟩) δ) :=
  congrArg (fun h ↦ (ConcreteCategory.hom h) δ) (f.naturality σ.op)

/-- Reindexing a dependent presheaf along a context morphism `f : Δ ⟶ Γ`. -/
@[expose]
def reindex {Δ Γ : CubicalSet.{u}}
    (A : DepPresheaf.{u, v} Γ) (f : Δ ⟶ Γ) : DepPresheaf.{u, v} Δ where
  obj δ := A.obj (f.app _ δ)
  subst := fun {m n} σ {δ} a ↦
    cast (congrArg A.obj (natTrans_naturality_apply f σ δ).symm) (A.subst σ a)
  subst_id {n} {δ} a :=
    HEq.trans (cast_heq _ _) (A.subst_id a)
  subst_comp := fun {k m n} τ σ {δ} a ↦ by
    refine HEq.trans (cast_heq _ _) ?_
    refine HEq.trans (A.subst_comp τ σ a) ?_
    refine HEq.symm (HEq.trans (cast_heq _ _) ?_)
    exact A.subst_heq rfl (natTrans_naturality_apply f σ δ) (cast_heq _ _)

/-- Context extension `Γ.ext A` (`Σ γ : Γ, A γ`). -/
@[expose]
def ext {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) : CubicalSet.{max u v} where
  obj n := Σ γ : Γ.obj (op ⟨(unop n).dim⟩), A.obj γ
  map f := TypeCat.ofHom fun p ↦ ⟨CubicalSet.restrict f.unop p.1, A.subst f.unop p.2⟩
  map_id n := by
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, a⟩ ↦ ?_))
    apply Sigma.ext
    · exact CubicalSet.restrict_id γ
    · exact A.subst_id a
  map_comp f g := by
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, a⟩ ↦ ?_))
    apply Sigma.ext
    · exact CubicalSet.restrict_comp g.unop f.unop γ
    · exact A.subst_comp g.unop f.unop a

/-- Restriction on `A.ext` acts componentwise. -/
@[simp]
theorem restrict_ext {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (a : A.obj γ) :
    CubicalSet.restrict (Γ := A.ext) σ ⟨γ, a⟩ = ⟨CubicalSet.restrict σ γ, A.subst σ a⟩ := by rfl

/-- A semantic term (global natural section) of `A` over `Γ`. -/
@[ext]
structure Tm {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) : Type (max u v) where
  /-- Component at stage `n` and context element `γ`. -/
  app : ∀ {n : ℕ} (γ : Γ.obj (op ⟨n⟩)), A.obj γ
  /-- Naturality under cube substitutions. -/
  natural : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)),
    A.subst σ (app γ) = app (CubicalSet.restrict σ γ)

/-- Same-universe section morphism `Γ ⟶ A.ext` when `u = v`. -/
def sectionHom {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, u} Γ} (a : Tm A) :
    Γ ⟶ A.ext where
  app _ := TypeCat.ofHom fun γ ↦ ⟨γ, a.app γ⟩
  naturality _ _ f := by
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun γ ↦ ?_))
    apply Sigma.ext
    · rfl
    · exact (heq_of_eq (a.natural f.unop γ)).symm

end DepPresheaf

namespace CubeCat

/-- Representable cubical set `y(n)` (lifted to universe `u`): `m`-cubes are morphisms `m ⟶ n`. -/
@[expose]
def yoneda (n : ℕ) : CubicalSet.{u} where
  obj m := ULift.{u} (CubeCat.mk (unop m).dim ⟶ CubeCat.mk n)
  map f := TypeCat.ofHom fun p ↦ ULift.up (f.unop ≫ p.down)
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨σ⟩ ↦ by
    exact congrArg ULift.up (Category.id_comp σ)))
  map_comp _ _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨σ⟩ ↦ by
    exact congrArg ULift.up (Category.assoc _ _ σ)))

/-- Restricting a cube in `CubeCat.yoneda n` acts by precomposition. -/
@[simp]
theorem restrict_yoneda {m k n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk k)
    (σ : CubeCat.mk k ⟶ CubeCat.mk n) :
    CubicalSet.restrict (Γ := CubeCat.yoneda.{u} n) τ (ULift.up σ) = ULift.up (τ ≫ σ) := by rfl

end CubeCat

namespace CubicalSet

/-- Yoneda morphism `y(n) ⟶ Γ` classified by an `n`-cube `γ : Γ.obj (op ⟨n⟩)`. -/
@[expose]
def ofCube {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) : CubeCat.yoneda.{u} n ⟶ Γ where
  app _ := TypeCat.ofHom fun p ↦ CubicalSet.restrict p.down γ
  naturality _ _ f := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨σ⟩ ↦ by
    change CubicalSet.restrict (f.unop ≫ σ) γ = CubicalSet.restrict f.unop (CubicalSet.restrict σ γ)
    exact CubicalSet.restrict_comp f.unop σ γ))

/-- Applying `ofCube γ` at a morphism `σ` yields `CubicalSet.restrict σ γ`. -/
@[simp]
theorem ofCube_app {Γ : CubicalSet.{u}} {n m : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    (CubicalSet.ofCube γ).app (op ⟨m⟩) (ULift.up σ) = CubicalSet.restrict σ γ := by rfl

end CubicalSet

namespace DepPresheaf

/-- Any fiber element `a : A.obj γ` induces a semantic term of `A.reindex (ofCube γ)`. -/
def tmOfEl {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ) : Tm (A.reindex (CubicalSet.ofCube γ)) where
  app p := A.subst p.down a
  natural σ p := eq_of_heq (by
    change cast _ (A.subst σ (A.subst p.down a)) ≍ A.subst (σ ≫ p.down) a
    exact HEq.trans (cast_heq _ _) (A.subst_comp σ p.down a).symm)

end DepPresheaf

end Papers.arxiv_2511_21209
