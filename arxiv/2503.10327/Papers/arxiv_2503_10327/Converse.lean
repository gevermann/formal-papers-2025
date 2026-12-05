module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import Papers.arxiv_2503_10327.BraidedQuiver
public import PaperLib.CategoryTheory.Garside.Divisibility
public import PaperLib.CategoryTheory.Garside.CyclicSystem
public import PaperLib.CategoryTheory.Garside.LeftComplemented

/-!
# Converse Construction of Yang--Baxter Maps from Category Presentations

Formalization of Section 6.1 of Davide Ferri and Youichi Shibukawa,
*Structure groupoids of quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`):
converse presentation hypotheses (`i`--`iii'`, `v`) on `(V, R)`, deduced identities (`iv`, `iv'`),
left-non-degenerate weak RC-systems inducing braided quivers, the key cancellation and
two-way bijection lemmas, the main converse theorem constructing an involutive non-degenerate YBM
`converseYBM hR` with `StructCat (converseYBM hR) ≌ Quotient R`, and the dual co-RC
characterization via `convBullet'`. All declarations live in `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Converse presentations**: `SymRel`, `quotientSymRelEquiv`, `IsConversePresentation`,
  `convStar`, `convZ`, `convStarTotal`, `convStar'`, `convBullet`, `convZ'`, `convBulletTotal`,
  `convBullet'`, `conv_iv`, `conv_iv_op`.
* **Weak RC-system to YBM**: `midVertexOfWeakRC`, `lActOfWeakRC`, `rActOfWeakRC`,
  `sigmaOfWeakRC`, `isYangBaxterMap_sigmaOfWeakRC`.
* **Converse lemmas**: `convStarTotal_bijective`, `convBulletTotal_bijective`,
  `convStarTotal_bulletTotal_self`, `convBulletTotal_starTotal_self`, `convBulletTotal_rAct`,
  `convStarTotal_eq_of_convZ_eq`, `convStarTotal_convZ_eq`.
* **Main theorem and co-RC duality**: `converseYBM`, `isYangBaxterMap_converseYBM`,
  `isInvolutive_converseYBM`, `isNondegenerate_converseYBM`, `structCatEquivOfConverse`,
  `convBullet'_isWeakCoRC`, `converseYBM_apply_convBulletTotal`.

## Source correspondence

* `main.tex`:
  - Conditions `i`--`iii'`, `v` and Lemma (`iv`, `iv'`): `IsConversePresentation`,
    `conv_iv`, `conv_iv_op`.
  - `\label{prop:lnd_weakRCs_is_braiding}`: `sigmaOfWeakRC`, `isYangBaxterMap_sigmaOfWeakRC`.
  - `\label{lem:xxxx}` (`convStarTotal_bulletTotal_self`),
    `\label{lem:dualxxxx}` (`convBulletTotal_starTotal_self`),
    `\label{cor:bab}` (`convBulletTotal_rAct`),
    `\label{lem:z_star}` (`convStarTotal_eq_of_convZ_eq`),
    `\label{lem:two_ways}` (`convStarTotal_convZ_eq`).
  - `\label{thm:converse}`: `converseYBM`, `isYangBaxterMap_converseYBM`,
    `isInvolutive_converseYBM`, `isNondegenerate_converseYBM`, `structCatEquivOfConverse`,
    `convBullet'_isWeakCoRC`, `converseYBM_apply_convBulletTotal`.

## Formalization notes

None (the harmless citation typo in the proof of Lemma `iv` in `arXiv:2503.10327` citing
condition `iiia` instead of `iiib` is resolved directly by using `iiib`).
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

private lemma functor_map_eqToHom {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp

/-! ### 1. Symmetric relation closure and converse presentations -/

section Presentation

variable {V : Type u} [Q : Quiver.{v} V]

/-- Symmetrization of a hom-relation `R` on `Paths V`. -/
@[expose] def SymRel (R : HomRel (Paths V)) : HomRel (Paths V) :=
  fun ⦃_ _⦄ p q ↦ R p q ∨ R q p

theorem symRel_def (R : HomRel (Paths V)) {X Y : Paths V} (p q : X ⟶ Y) :
    SymRel R p q ↔ R p q ∨ R q p := Iff.rfl

@[simp, grind =] theorem symRel_iff (R : HomRel (Paths V)) {X Y : Paths V} (p q : X ⟶ Y) :
    SymRel R p q ↔ R p q ∨ R q p := Iff.rfl

theorem SymRel.symm {R : HomRel (Paths V)} {X Y : Paths V} {p q : X ⟶ Y}
    (h : SymRel R p q) : SymRel R q p := Or.symm h

/-- Canonical equivalence `Quotient R ≌ Quotient (SymRel R)` preserving objects and generators.
-/
noncomputable def quotientSymRelEquiv (R : HomRel (Paths V)) :
    CategoryTheory.Quotient R ≌ CategoryTheory.Quotient (SymRel R) where
  functor := CategoryTheory.Quotient.lift R (CategoryTheory.Quotient.functor (SymRel R))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound (SymRel R) (Or.inl h))
  inverse := CategoryTheory.Quotient.lift (SymRel R) (CategoryTheory.Quotient.functor R)
    (fun _ _ _ _ h ↦ h.elim (fun hr ↦ CategoryTheory.Quotient.sound R hr)
      (fun hr ↦ (CategoryTheory.Quotient.sound R hr).symm))
  unitIso := eqToIso (by
    symm
    apply CategoryTheory.Quotient.lift_unique' R
    rw [← Functor.assoc, CategoryTheory.Quotient.lift_spec, CategoryTheory.Quotient.lift_spec,
      Functor.comp_id])
  counitIso := eqToIso (by
    apply CategoryTheory.Quotient.lift_unique' (SymRel R)
    rw [← Functor.assoc, CategoryTheory.Quotient.lift_spec, CategoryTheory.Quotient.lift_spec,
      Functor.comp_id])
  functor_unitIso_comp X := by
    simp only [eqToIso.hom, eqToHom_app]
    rw [functor_map_eqToHom, eqToHom_trans, eqToHom_refl]

private lemma twoPath_eq_iff {x m₁ m₂ y : V}
    (a₁ : x ⟶ m₁) (v₁ : m₁ ⟶ y) (a₂ : x ⟶ m₂) (v₂ : m₂ ⟶ y) :
    ((Paths.of V).map a₁ ≫ (Paths.of V).map v₁ :
        (Paths.of V).obj x ⟶ (Paths.of V).obj y) =
      (Paths.of V).map a₂ ≫ (Paths.of V).map v₂ ↔
      Quiver.Star.mk a₁ = Quiver.Star.mk a₂ ∧ Quiver.Costar.mk v₁ = Quiver.Costar.mk v₂ := by
  constructor
  · intro h
    have hc : (Path.nil.cons a₁).cons v₁ = (Path.nil.cons a₂).cons v₂ := h
    obtain ⟨rfl, ha, hv⟩ := Path.cons.inj hc
    have h₁ : Path.nil.cons a₁ = Path.nil.cons a₂ := eq_of_heq ha
    have h₂ : a₁ = a₂ := eq_of_heq (Path.cons.inj h₁).2.2
    subst h₂; rw [eq_of_heq hv]; exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨hm, ha⟩ := Sigma.mk.inj h₁
    subst hm; obtain rfl : a₁ = a₂ := eq_of_heq ha
    obtain rfl : v₁ = v₂ := eq_of_heq (Sigma.mk.inj h₂).2; rfl

private lemma star_mk_homOfEq {a b c : V} (x : a ⟶ b) (h : b = c) :
    (⟨c, Quiver.homOfEq x rfl h⟩ : Quiver.Star a) = ⟨b, x⟩ := by subst h; rfl

private lemma total_mk_homOfEq_right {a b₁ b₂ : V} (f : a ⟶ b₁) (h : b₁ = b₂) :
    (Quiver.Total.mk a b₂ (Quiver.homOfEq f rfl h) : Quiver.Total V) =
      Quiver.Total.mk a b₁ f := by subst h; rfl

private lemma total_mk_homOfEq_left {a₁ a₂ b : V} (f : a₁ ⟶ b) (h : a₁ = a₂) :
    (Quiver.Total.mk a₂ b (Quiver.homOfEq f h rfl) : Quiver.Total V) =
      Quiver.Total.mk a₁ b f := by subst h; rfl

private lemma total_eq_of_heq {a₁ b₁ a₂ b₂ : V} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : f₁ ≍ f₂) :
    (Quiver.Total.mk a₁ b₁ f₁ : Quiver.Total V) = Quiver.Total.mk a₂ b₂ f₂ := by
  subst ha hb; obtain rfl : f₁ = f₂ := eq_of_heq hf; rfl

private lemma total_eq_star_and_costar {a₁ b₁ a₂ b₂ : V} (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂)
    (h : (Quiver.Total.mk a₁ b₁ f₁ : Quiver.Total V) = Quiver.Total.mk a₂ b₂ f₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ f₁ ≍ f₂ :=
  let ⟨h1, h2, h3⟩ := Quiver.Total.ext_iff.mp h; ⟨h1, h2, h3⟩

private lemma star_eq_of_total_eq {a b₁ b₂ : V} {f₁ : a ⟶ b₁} {f₂ : a ⟶ b₂}
    (h : (Quiver.Total.mk a b₁ f₁ : Quiver.Total V) = Quiver.Total.mk a b₂ f₂) :
    Quiver.Star.mk f₁ = Quiver.Star.mk f₂ := by
  obtain ⟨_, hb, hf⟩ := total_eq_star_and_costar f₁ f₂ h; cases hb; rw [eq_of_heq hf]

private lemma costar_eq_of_total_eq {a₁ a₂ b : V} {f₁ : a₁ ⟶ b} {f₂ : a₂ ⟶ b}
    (h : (Quiver.Total.mk a₁ b f₁ : Quiver.Total V) = Quiver.Total.mk a₂ b f₂) :
    Quiver.Costar.mk f₁ = Quiver.Costar.mk f₂ := by
  obtain ⟨ha, _, hf⟩ := total_eq_star_and_costar f₁ f₂ h; cases ha; rw [eq_of_heq hf]

/-- Converse presentation conditions `i`--`iii'` and `v` on a quiver `(V, Q)` with relation `R`
on `Paths V`. -/
structure IsConversePresentation (R : HomRel (Paths V)) : Prop where
  /-- Condition `i` (quadratic): every relation in `R` equates two length-`2` paths. -/
  cond_i_len : ∀ ⦃x y : V⦄ ⦃p q : (Paths.of V).obj x ⟶ (Paths.of V).obj y⦄, R p q →
    ∃ (m₁ m₂ : V) (a : x ⟶ m₁) (v : m₁ ⟶ y) (b : x ⟶ m₂) (w : m₂ ⟶ y),
      p = (Paths.of V).map a ≫ (Paths.of V).map v ∧
      q = (Paths.of V).map b ≫ (Paths.of V).map w
  /-- Condition `i` (uniqueness): every length-`2` path appears in at most one relation. -/
  cond_i_unique : ∀ ⦃X Y : Paths V⦄ (p q₁ q₂ : X ⟶ Y),
    SymRel R p q₁ → SymRel R p q₂ → q₁ = q₂
  /-- Condition `ii`: distinct co-initial arrows `a ≠ b` admit a unique relation `a|v ~ b|w`. -/
  cond_ii : ∀ ⦃lam : V⦄ (a b : Quiver.Star lam), a ≠ b →
    ∃! t : Σ d : V, (a.1 ⟶ d) × (b.1 ⟶ d),
      SymRel R ((Paths.of V).map a.2 ≫ (Paths.of V).map t.2.1)
        ((Paths.of V).map b.2 ≫ (Paths.of V).map t.2.2)
  /-- Condition `ii'`: distinct co-terminal arrows `a ≠ b` admit a unique relation `v|a ~ w|b`. -/
  cond_ii_op : ∀ ⦃mu : V⦄ (a b : Quiver.Costar mu), a ≠ b →
    ∃! t : Σ d : V, (d ⟶ a.1) × (d ⟶ b.1),
      SymRel R ((Paths.of V).map t.2.1 ≫ (Paths.of V).map a.2)
        ((Paths.of V).map t.2.2 ≫ (Paths.of V).map b.2)
  /-- Condition `iii`: every `a : x ⟶ y` admits a unique `z_a : Quiver.Star y` satisfying `iiia`
  and `iiib`. -/
  cond_iii : ∀ ⦃x y : V⦄ (a : x ⟶ y), ∃! z : Quiver.Star y,
    (∀ v : Quiver.Star y, v ≠ z → ∃ (b : Quiver.Star x) (w : b.1 ⟶ v.1),
      b ≠ ⟨y, a⟩ ∧ SymRel R ((Paths.of V).map a ≫ (Paths.of V).map v.2)
        ((Paths.of V).map b.2 ≫ (Paths.of V).map w)) ∧
    (∀ (b : Quiver.Star x) (w : b.1 ⟶ z.1),
      SymRel R ((Paths.of V).map a ≫ (Paths.of V).map z.2)
        ((Paths.of V).map b.2 ≫ (Paths.of V).map w) →
      b = ⟨y, a⟩ ∧ w ≍ z.2)
  /-- Condition `iii'`: every `a : x ⟶ y` admits a unique `z^a : Quiver.Costar x` satisfying `iii'a`
  and `iii'b`. -/
  cond_iii_op : ∀ ⦃x y : V⦄ (a : x ⟶ y), ∃! z' : Quiver.Costar x,
    (∀ v : Quiver.Costar x, v ≠ z' → ∃ (b : Quiver.Costar y) (w : v.1 ⟶ b.1),
      b ≠ ⟨x, a⟩ ∧ SymRel R ((Paths.of V).map v.2 ≫ (Paths.of V).map a)
        ((Paths.of V).map w ≫ (Paths.of V).map b.2)) ∧
    (∀ (b : Quiver.Costar y) (w : z'.1 ⟶ b.1),
      SymRel R ((Paths.of V).map z'.2 ≫ (Paths.of V).map a)
        ((Paths.of V).map w ≫ (Paths.of V).map b.2) →
      b = ⟨x, a⟩ ∧ w ≍ z'.2)
  /-- Condition `v`: the RC-law `(a ⋆ b) ⋆ (a ⋆ c) = (b ⋆ a) ⋆ (b ⋆ c)` for pairwise distinct
  co-initial arrows `a, b, c`. -/
  cond_v : ∀ ⦃lam : V⦄ (a b c : Quiver.Star lam), a ≠ b → a ≠ c → b ≠ c →
    ∀ {d₁ d₂ d₃ d₄ : V} {ab : a.1 ⟶ d₁} {ba : b.1 ⟶ d₁}
      {ac : a.1 ⟶ d₂} {ca : c.1 ⟶ d₂}
      {bc : b.1 ⟶ d₃} {cb : c.1 ⟶ d₃}
      {ab_ac : d₁ ⟶ d₄} {ac_ab : d₂ ⟶ d₄},
      SymRel R ((Paths.of V).map a.2 ≫ (Paths.of V).map ab)
        ((Paths.of V).map b.2 ≫ (Paths.of V).map ba) →
      SymRel R ((Paths.of V).map a.2 ≫ (Paths.of V).map ac)
        ((Paths.of V).map c.2 ≫ (Paths.of V).map ca) →
      SymRel R ((Paths.of V).map b.2 ≫ (Paths.of V).map bc)
        ((Paths.of V).map c.2 ≫ (Paths.of V).map cb) →
      SymRel R ((Paths.of V).map ab ≫ (Paths.of V).map ab_ac)
        ((Paths.of V).map ac ≫ (Paths.of V).map ac_ab) →
      ∃ (d₅ : V) (ba_bc : d₁ ⟶ d₅) (bc_ba : d₃ ⟶ d₅),
        SymRel R ((Paths.of V).map ba ≫ (Paths.of V).map ba_bc)
          ((Paths.of V).map bc ≫ (Paths.of V).map bc_ba) ∧
        (Quiver.Total.mk d₁ d₄ ab_ac : Quiver.Total V) = Quiver.Total.mk d₁ d₅ ba_bc

/-! ### 2. Operations `⋆`, `z_a`, `⋆'`, `•`, `z^a`, `•'` and Lemma `iv`/`iv'` -/

section Operations

variable {R : HomRel (Paths V)}

/-- Partial co-initial star operation `x ⋆ y` for distinct `x, y : Quiver.Star a`. -/
@[expose] noncomputable def convStar (hR : IsConversePresentation R) ⦃a b c : V⦄
    (x : a ⟶ b) (y : a ⟶ c) : Option (Quiver.Star b) :=
  let _ := Classical.propDecidable (Quiver.Star.mk x = Quiver.Star.mk y)
  if h : Quiver.Star.mk x = Quiver.Star.mk y then none
  else let t := Classical.choose (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ h).exists; some ⟨t.1, t.2.1⟩

/-- The distinguished outgoing arrow `z_a : Quiver.Star y` associated to `a : x ⟶ y`. -/
@[expose] noncomputable def convZ (hR : IsConversePresentation R) ⦃x y : V⦄ (a : x ⟶ y) :
    Quiver.Star y := Classical.choose (hR.cond_iii a).exists

/-- Total co-initial star extension `x ⋆' y` taking `convZ hR x` when `x = y` in `Star a`. -/
@[expose] noncomputable def convStarTotal (hR : IsConversePresentation R) ⦃a b c : V⦄
    (x : a ⟶ b) (y : a ⟶ c) : Quiver.Star b :=
  let _ := Classical.propDecidable (Quiver.Star.mk x = Quiver.Star.mk y)
  if h : Quiver.Star.mk x = Quiver.Star.mk y then convZ hR x
  else let t := Classical.choose (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ h).exists; ⟨t.1, t.2.1⟩

/-- Option-valued wrapper `convStar' hR x y := some (convStarTotal hR x y)`. -/
@[expose] noncomputable def convStar' (hR : IsConversePresentation R) ⦃a b c : V⦄
    (x : a ⟶ b) (y : a ⟶ c) : Option (Quiver.Star b) := some (convStarTotal hR x y)

/-- Partial co-terminal bullet operation `x • y` for distinct `x, y : Quiver.Costar c`. -/
@[expose] noncomputable def convBullet (hR : IsConversePresentation R) ⦃a b c : V⦄
    (x : a ⟶ c) (y : b ⟶ c) : Option (Quiver.Costar a) :=
  let _ := Classical.propDecidable (Quiver.Costar.mk x = Quiver.Costar.mk y)
  if h : Quiver.Costar.mk x = Quiver.Costar.mk y then none
  else let t := Classical.choose (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ h).exists; some ⟨t.1, t.2.1⟩

/-- The distinguished incoming arrow `z^a : Quiver.Costar x` associated to `a : x ⟶ y`. -/
@[expose] noncomputable def convZ' (hR : IsConversePresentation R) ⦃x y : V⦄ (a : x ⟶ y) :
    Quiver.Costar x := Classical.choose (hR.cond_iii_op a).exists

/-- Total co-terminal bullet extension `x •' y` taking `convZ' hR x` when `x = y` in `Costar c`. -/
@[expose] noncomputable def convBulletTotal (hR : IsConversePresentation R) ⦃a b c : V⦄
    (x : a ⟶ c) (y : b ⟶ c) : Quiver.Costar a :=
  let _ := Classical.propDecidable (Quiver.Costar.mk x = Quiver.Costar.mk y)
  if h : Quiver.Costar.mk x = Quiver.Costar.mk y then convZ' hR x
  else let t := Classical.choose (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ h).exists; ⟨t.1, t.2.1⟩

/-- Option-valued wrapper `convBullet' hR x y := some (convBulletTotal hR x y)`. -/
@[expose] noncomputable def convBullet' (hR : IsConversePresentation R) ⦃a b c : V⦄
    (x : a ⟶ c) (y : b ⟶ c) : Option (Quiver.Costar a) := some (convBulletTotal hR x y)

variable (hR : IsConversePresentation R)

theorem convStar'_def ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c) :
    convStar' hR x y = some (convStarTotal hR x y) := rfl

@[simp, grind =] theorem convStar'_apply ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c) :
    convStar' hR x y = some (convStarTotal hR x y) := rfl

theorem convBullet'_def ⦃a b c : V⦄ (x : a ⟶ c) (y : b ⟶ c) :
    convBullet' hR x y = some (convBulletTotal hR x y) := rfl

@[simp, grind =] theorem convBullet'_apply ⦃a b c : V⦄ (x : a ⟶ c) (y : b ⟶ c) :
    convBullet' hR x y = some (convBulletTotal hR x y) := rfl

@[simp] theorem convStarTotal_self {a b : V} (x : a ⟶ b) : convStarTotal hR x x = convZ hR x := by
  dsimp [convStarTotal]; split_ifs <;> first | rfl | contradiction

theorem convStarTotal_of_eq {a b c : V} {x : a ⟶ b} {y : a ⟶ c}
    (h : Quiver.Star.mk x = Quiver.Star.mk y) : convStarTotal hR x y = convZ hR x := by
  dsimp [convStarTotal]; split_ifs; rfl

theorem convStarTotal_of_ne {a b c : V} {x : a ⟶ b} {y : a ⟶ c}
    (h : Quiver.Star.mk x ≠ Quiver.Star.mk y) : convStar hR x y = some (convStarTotal hR x y) := by
  dsimp [convStar, convStarTotal]; split_ifs <;> first | contradiction | rfl

@[simp] theorem convBulletTotal_self {a c : V} (x : a ⟶ c) :
    convBulletTotal hR x x = convZ' hR x := by
  dsimp [convBulletTotal]; split_ifs <;> first | rfl | contradiction

theorem convBulletTotal_of_eq {a b c : V} {x : a ⟶ c} {y : b ⟶ c}
    (h : Quiver.Costar.mk x = Quiver.Costar.mk y) : convBulletTotal hR x y = convZ' hR x := by
  dsimp [convBulletTotal]; split_ifs; rfl

theorem convBulletTotal_of_ne {a b c : V} {x : a ⟶ c} {y : b ⟶ c}
    (h : Quiver.Costar.mk x ≠ Quiver.Costar.mk y) :
    convBullet hR x y = some (convBulletTotal hR x y) := by
  dsimp [convBullet, convBulletTotal]; split_ifs <;> first | contradiction | rfl

private lemma convStarTotal_congr_left {x y₁ y₂ w : V} {a₁ : x ⟶ y₁} {a₂ : x ⟶ y₂}
    (ha : Quiver.Star.mk a₁ = Quiver.Star.mk a₂) (b : x ⟶ w) :
    (Quiver.Total.mk y₁ (convStarTotal hR a₁ b).1 (convStarTotal hR a₁ b).2 : Quiver.Total V) =
      Quiver.Total.mk y₂ (convStarTotal hR a₂ b).1 (convStarTotal hR a₂ b).2 := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj ha; obtain rfl : a₁ = a₂ := eq_of_heq h; rfl

private lemma convStarTotal_congr_right {x y w₁ w₂ : V} (a : x ⟶ y)
    {b₁ : x ⟶ w₁} {b₂ : x ⟶ w₂} (hb : Quiver.Star.mk b₁ = Quiver.Star.mk b₂) :
    convStarTotal hR a b₁ = convStarTotal hR a b₂ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj hb; obtain rfl : b₁ = b₂ := eq_of_heq h; rfl

private lemma convBulletTotal_congr_left {x₁ x₂ y w : V} {a₁ : x₁ ⟶ y} {a₂ : x₂ ⟶ y}
    (ha : Quiver.Costar.mk a₁ = Quiver.Costar.mk a₂) (b : w ⟶ y) :
    (Quiver.Total.mk (convBulletTotal hR a₁ b).1 x₁ (convBulletTotal hR a₁ b).2 : Quiver.Total V) =
      Quiver.Total.mk (convBulletTotal hR a₂ b).1 x₂ (convBulletTotal hR a₂ b).2 := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj ha; obtain rfl : a₁ = a₂ := eq_of_heq h; rfl

private lemma convBulletTotal_congr_right {x y w₁ w₂ : V} (a : x ⟶ y)
    {b₁ : w₁ ⟶ y} {b₂ : w₂ ⟶ y} (hb : Quiver.Costar.mk b₁ = Quiver.Costar.mk b₂) :
    convBulletTotal hR a b₁ = convBulletTotal hR a b₂ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj hb; obtain rfl : b₁ = b₂ := eq_of_heq h; rfl

theorem convZ_iiia {x y : V} (a : x ⟶ y) (v : Quiver.Star y) (hv : v ≠ convZ hR a) :
    ∃ (b : Quiver.Star x) (w : b.1 ⟶ v.1),
      b ≠ ⟨y, a⟩ ∧ SymRel R ((Paths.of V).map a ≫ (Paths.of V).map v.2)
        ((Paths.of V).map b.2 ≫ (Paths.of V).map w) :=
  (Classical.choose_spec (hR.cond_iii a).exists).1 v hv

theorem convZ_iiib {x y : V} (a : x ⟶ y) (b : Quiver.Star x) (w : b.1 ⟶ (convZ hR a).1)
    (hrel : SymRel R ((Paths.of V).map a ≫ (Paths.of V).map (convZ hR a).2)
      ((Paths.of V).map b.2 ≫ (Paths.of V).map w)) : b = ⟨y, a⟩ ∧ w ≍ (convZ hR a).2 :=
  (Classical.choose_spec (hR.cond_iii a).exists).2 b w hrel

theorem convZ'_iiia {x y : V} (a : x ⟶ y) (v : Quiver.Costar x) (hv : v ≠ convZ' hR a) :
    ∃ (b : Quiver.Costar y) (w : v.1 ⟶ b.1),
      b ≠ ⟨x, a⟩ ∧ SymRel R ((Paths.of V).map v.2 ≫ (Paths.of V).map a)
        ((Paths.of V).map w ≫ (Paths.of V).map b.2) :=
  (Classical.choose_spec (hR.cond_iii_op a).exists).1 v hv

theorem convZ'_iiib {x y : V} (a : x ⟶ y) (b : Quiver.Costar y) (w : (convZ' hR a).1 ⟶ b.1)
    (hrel : SymRel R ((Paths.of V).map (convZ' hR a).2 ≫ (Paths.of V).map a)
      ((Paths.of V).map w ≫ (Paths.of V).map b.2)) : b = ⟨x, a⟩ ∧ w ≍ (convZ' hR a).2 :=
  (Classical.choose_spec (hR.cond_iii_op a).exists).2 b w hrel

theorem convStarTotal_spec {a b c : V} (x : a ⟶ b) (y : a ⟶ c)
    (h : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    ∃ w : c ⟶ (convStarTotal hR x y).1,
      SymRel R ((Paths.of V).map x ≫ (Paths.of V).map (convStarTotal hR x y).2)
        ((Paths.of V).map y ≫ (Paths.of V).map w) := by
  let t := Classical.choose (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ h).exists
  have ht : convStarTotal hR x y = ⟨t.1, t.2.1⟩ := by
    dsimp [convStarTotal]; split_ifs <;> first | contradiction | rfl
  rw [ht]; exact ⟨t.2.2, Classical.choose_spec (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ h).exists⟩

theorem convStarTotal_eq_of_rel {a b c d : V} {x : a ⟶ b} {y : a ⟶ c}
    (h : Quiver.Star.mk x ≠ Quiver.Star.mk y) {v : b ⟶ d} {w : c ⟶ d}
    (hrel : SymRel R ((Paths.of V).map x ≫ (Paths.of V).map v)
      ((Paths.of V).map y ≫ (Paths.of V).map w)) : convStarTotal hR x y = ⟨d, v⟩ := by
  dsimp [convStarTotal]; split_ifs with he
  · exact absurd he h
  · have huniq := (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ he).unique (y₂ := ⟨d, v, w⟩)
      (Classical.choose_spec (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ he).exists) hrel
    change (⟨(Classical.choose (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ he).exists).1,
      (Classical.choose (hR.cond_ii ⟨b, x⟩ ⟨c, y⟩ he).exists).2.1⟩ : Quiver.Star b) = ⟨d, v⟩
    rw [huniq]

private lemma star_snd_eq_homOfEq {a : V} {s₁ s₂ : Quiver.Star a} (h : s₁ = s₂) :
    s₁.2 = Quiver.homOfEq s₂.2 rfl (congrArg Sigma.fst h).symm := by subst h; rfl

private lemma costar_snd_eq_homOfEq {a : V} {s₁ s₂ : Quiver.Costar a} (h : s₁ = s₂) :
    s₁.2 = Quiver.homOfEq s₂.2 (congrArg Sigma.fst h).symm rfl := by subst h; rfl

theorem convStarTotal_symm_rel {a b c : V} (x : a ⟶ b) (y : a ⟶ c)
    (h : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    ∃ hd : (convStarTotal hR x y).1 = (convStarTotal hR y x).1,
      SymRel R ((Paths.of V).map x ≫ (Paths.of V).map (convStarTotal hR x y).2)
        ((Paths.of V).map y ≫
          (Paths.of V).map (Quiver.homOfEq (convStarTotal hR y x).2 rfl hd.symm)) := by
  obtain ⟨w, hw⟩ := convStarTotal_spec hR x y h
  have hsym := convStarTotal_eq_of_rel hR (Ne.symm h) hw.symm
  refine ⟨(congrArg Sigma.fst hsym).symm, ?_⟩
  rwa [← star_snd_eq_homOfEq hsym.symm]

theorem convStarTotal_target_eq {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    (convStarTotal hR x y).1 = (convStarTotal hR y x).1 := by
  by_cases h : Quiver.Star.mk x = Quiver.Star.mk y
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj h; obtain rfl : x = y := eq_of_heq hx; rfl
  · exact (convStarTotal_symm_rel hR x y h).1

theorem convBulletTotal_spec {a b c : V} (x : a ⟶ c) (y : b ⟶ c)
    (h : Quiver.Costar.mk x ≠ Quiver.Costar.mk y) :
    ∃ w : (convBulletTotal hR x y).1 ⟶ b,
      SymRel R ((Paths.of V).map (convBulletTotal hR x y).2 ≫ (Paths.of V).map x)
        ((Paths.of V).map w ≫ (Paths.of V).map y) := by
  let t := Classical.choose (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ h).exists
  have ht : convBulletTotal hR x y = ⟨t.1, t.2.1⟩ := by
    dsimp [convBulletTotal]; split_ifs <;> first | contradiction | rfl
  rw [ht]; exact ⟨t.2.2, Classical.choose_spec (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ h).exists⟩

theorem convBulletTotal_eq_of_rel {a b c d : V} {x : a ⟶ c} {y : b ⟶ c}
    (h : Quiver.Costar.mk x ≠ Quiver.Costar.mk y) {v : d ⟶ a} {w : d ⟶ b}
    (hrel : SymRel R ((Paths.of V).map v ≫ (Paths.of V).map x)
      ((Paths.of V).map w ≫ (Paths.of V).map y)) : convBulletTotal hR x y = ⟨d, v⟩ := by
  dsimp [convBulletTotal]; split_ifs with he
  · exact absurd he h
  · have huniq := (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ he).unique (y₂ := ⟨d, v, w⟩)
      (Classical.choose_spec (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ he).exists) hrel
    change (⟨(Classical.choose (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ he).exists).1,
      (Classical.choose (hR.cond_ii_op ⟨a, x⟩ ⟨b, y⟩ he).exists).2.1⟩ : Quiver.Costar a) = ⟨d, v⟩
    rw [huniq]

theorem convBulletTotal_symm_rel {a b c : V} (x : a ⟶ c) (y : b ⟶ c)
    (h : Quiver.Costar.mk x ≠ Quiver.Costar.mk y) :
    ∃ hd : (convBulletTotal hR x y).1 = (convBulletTotal hR y x).1,
      SymRel R ((Paths.of V).map (convBulletTotal hR x y).2 ≫ (Paths.of V).map x)
        ((Paths.of V).map (Quiver.homOfEq (convBulletTotal hR y x).2 hd.symm rfl) ≫
          (Paths.of V).map y) := by
  obtain ⟨w, hw⟩ := convBulletTotal_spec hR x y h
  have hsym := convBulletTotal_eq_of_rel hR (Ne.symm h) hw.symm
  refine ⟨(congrArg Sigma.fst hsym).symm, ?_⟩
  rwa [← costar_snd_eq_homOfEq hsym.symm]

theorem convBulletTotal_source_eq {a b c : V} (x : a ⟶ c) (y : b ⟶ c) :
    (convBulletTotal hR x y).1 = (convBulletTotal hR y x).1 := by
  by_cases h : Quiver.Costar.mk x = Quiver.Costar.mk y
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj h; obtain rfl : x = y := eq_of_heq hx; rfl
  · exact (convBulletTotal_symm_rel hR x y h).1

/-- Lemma (`iv`): if `a|v ~ a|w` in `SymRel R`, then `v = w = z_a`. -/
theorem conv_iv {x y d₁ d₂ : V} (a : x ⟶ y) {v : y ⟶ d₁} {w : y ⟶ d₂} (hd : d₁ = d₂)
    (hrel : SymRel R ((Paths.of V).map a ≫ (Paths.of V).map v)
      ((Paths.of V).map a ≫ (Paths.of V).map (Quiver.homOfEq w rfl hd.symm))) :
    Quiver.Star.mk v = convZ hR a ∧ Quiver.Star.mk w = convZ hR a := by
  subst hd
  have hv : Quiver.Star.mk v = convZ hR a := by
    by_contra hne
    obtain ⟨b, w', hba, hrel'⟩ := convZ_iiia hR a ⟨d₁, v⟩ hne
    exact hba ((twoPath_eq_iff a w b.2 w').mp (hR.cond_i_unique _ _ _ hrel hrel')).1.symm
  obtain ⟨hd', he⟩ := Sigma.mk.inj hv
  have hw : Quiver.Star.mk w = convZ hR a := by
    cases hd'; obtain rfl : v = (convZ hR a).2 := eq_of_heq he
    rw [eq_of_heq (convZ_iiib hR a ⟨y, a⟩ w hrel).2]; rfl
  exact ⟨hv, hw⟩

/-- Lemma (`iv'`): if `v|a ~ w|a` in `SymRel R`, then `v = w = z^a`. -/
theorem conv_iv_op {x y d₁ d₂ : V} (a : x ⟶ y) {v : d₁ ⟶ x} {w : d₂ ⟶ x} (hd : d₁ = d₂)
    (hrel : SymRel R ((Paths.of V).map v ≫ (Paths.of V).map a)
      ((Paths.of V).map (Quiver.homOfEq w hd.symm rfl) ≫ (Paths.of V).map a)) :
    Quiver.Costar.mk v = convZ' hR a ∧ Quiver.Costar.mk w = convZ' hR a := by
  subst hd
  have hv : Quiver.Costar.mk v = convZ' hR a := by
    by_contra hne
    obtain ⟨b, w', hba, hrel'⟩ := convZ'_iiia hR a ⟨d₁, v⟩ hne
    exact hba ((twoPath_eq_iff w a w' b.2).mp (hR.cond_i_unique _ _ _ hrel hrel')).2.symm
  obtain ⟨hd', he⟩ := Sigma.mk.inj hv
  have hw : Quiver.Costar.mk w = convZ' hR a := by
    cases hd'; obtain rfl : v = (convZ' hR a).2 := eq_of_heq he
    rw [eq_of_heq (convZ'_iiib hR a ⟨x, a⟩ w hrel).2]; rfl
  exact ⟨hv, hw⟩

end Operations

end Presentation

/-! ### 3. Left-non-degenerate weak RC-systems induce Yang--Baxter maps -/

section WeakRCToYBM

variable {V : Type u} [Q : Quiver.{v} V]
variable (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))

section LND

variable [IsWeakRC star] [IsLeftNondegenerateWeakRC star]

/-- Intermediate vertex `(x ⇀ y).1` induced by a left-non-degenerate weak RC-system `star`. -/
@[expose] noncomputable def midVertexOfWeakRC {a b c : V} (x : a ⟶ b) (_y : b ⟶ c) : V :=
  ((IsLeftNondegenerateWeakRC.leftActEquiv star x).symm ⟨c, _y⟩).1

/-- Left action `x ⇀ y` defined by `(x ⋆ - )⁻¹(y)`. -/
@[expose] noncomputable def lActOfWeakRC {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    a ⟶ midVertexOfWeakRC star x y :=
  ((IsLeftNondegenerateWeakRC.leftActEquiv star x).symm ⟨c, y⟩).2

omit [IsWeakRC star] in
private lemma star_lActOfWeakRC {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    star x (lActOfWeakRC star x y) = some ⟨c, y⟩ := by
  rw [IsLeftNondegenerateWeakRC.star_eq_leftActEquiv star x (lActOfWeakRC star x y)]
  exact congrArg some ((IsLeftNondegenerateWeakRC.leftActEquiv star x).apply_symm_apply ⟨c, y⟩)

/-- Right action `x ↼ y := (x ⇀ y) ⋆ x`. -/
@[expose] noncomputable def rActOfWeakRC {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    midVertexOfWeakRC star x y ⟶ c :=
  Quiver.homOfEq (IsLeftNondegenerateWeakRC.leftActEquiv star (lActOfWeakRC star x y) ⟨b, x⟩).2
    rfl (by
      have h1 : star x (lActOfWeakRC star x y) = some ⟨c, y⟩ := by
        rw [IsLeftNondegenerateWeakRC.star_eq_leftActEquiv star x (lActOfWeakRC star x y)]
        exact congrArg some
          ((IsLeftNondegenerateWeakRC.leftActEquiv star x).apply_symm_apply ⟨c, y⟩)
      exact (IsWeakRC.target_eq h1
        (IsLeftNondegenerateWeakRC.star_eq_leftActEquiv star (lActOfWeakRC star x y) x)).symm)

private lemma star_lActOfWeakRC_self {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    star (lActOfWeakRC star x y) x = some ⟨c, rActOfWeakRC star x y⟩ := by
  refine (IsLeftNondegenerateWeakRC.star_eq_leftActEquiv star
    (lActOfWeakRC star x y) x).trans (congrArg some ?_)
  dsimp [rActOfWeakRC]; exact (star_mk_homOfEq _ _).symm

/-- Fixed-vertex endomorphism `σ : Q ⊗ Q → Q ⊗ Q` associated to a left-non-degenerate weak
RC-system `(V, star)`. -/
@[expose] noncomputable def sigmaOfWeakRC : FixedHom (tensor Q Q) (tensor Q Q) where
  toFun {_ _} t :=
    ⟨midVertexOfWeakRC star t.fst t.snd,
      lActOfWeakRC star t.fst t.snd, rActOfWeakRC star t.fst t.snd⟩

@[simp, grind =] theorem midVertex_sigmaOfWeakRC {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    midVertex (sigmaOfWeakRC star) x y = midVertexOfWeakRC star x y := rfl

@[simp, grind =] theorem lAct_sigmaOfWeakRC {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    lAct (sigmaOfWeakRC star) x y = lActOfWeakRC star x y := rfl

@[simp, grind =] theorem rAct_sigmaOfWeakRC {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    rAct (sigmaOfWeakRC star) x y = rActOfWeakRC star x y := rfl

theorem star_lAct_sigmaOfWeakRC {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    star x (lAct (sigmaOfWeakRC star) x y) = some ⟨c, y⟩ := star_lActOfWeakRC star x y

theorem star_lAct_sigmaOfWeakRC_self {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    star (lAct (sigmaOfWeakRC star) x y) x = some ⟨c, rAct (sigmaOfWeakRC star) x y⟩ :=
  star_lActOfWeakRC_self star x y

private lemma leftActMap_sigmaOfWeakRC_eq_of_star {a b c d : V} (x : a ⟶ b) (y : b ⟶ c)
    (z : a ⟶ d) (hz : star x z = some ⟨c, y⟩) :
    Quiver.Star.mk z = leftActMap (sigmaOfWeakRC star) x ⟨c, y⟩ :=
  IsLeftInjectiveWeakRC.left_inj x hz (star_lAct_sigmaOfWeakRC star x y)

private lemma star_total_eq_of_sigma {a b c : V} (x : a ⟶ b) (y : b ⟶ c)
    (r : Quiver.Star a) (hr : Quiver.Star.mk (lAct (sigmaOfWeakRC star) x y) = r)
    {s : Quiver.Star r.1} (hs : star r.2 x = some s) :
    (Quiver.Total.mk r.1 s.1 s.2 : Quiver.Total V) =
      Quiver.Total.mk (midVertex (sigmaOfWeakRC star) x y) c (rAct (sigmaOfWeakRC star) x y) := by
  cases hr; cases (star_lAct_sigmaOfWeakRC_self star x y).symm.trans hs; rfl

private lemma total_eq_rAct_of_star_lAct {a b c d : V} (x : a ⟶ b) (y : b ⟶ c)
    {z : a ⟶ d} (hz : star x z = some ⟨c, y⟩) {r : Quiver.Star d} (hr : star z x = some r) :
    (Quiver.Total.mk d r.1 r.2 : Quiver.Total V) =
      Quiver.Total.mk (midVertex (sigmaOfWeakRC star) x y) c (rAct (sigmaOfWeakRC star) x y) :=
  star_total_eq_of_sigma star x y ⟨d, z⟩
    (leftActMap_sigmaOfWeakRC_eq_of_star star x y z hz).symm hr

/-- Proposition (`prop:lnd_weakRCs_is_braiding`): every left-non-degenerate weak RC-system
induces a quiver-theoretic Yang--Baxter map `sigmaOfWeakRC star`. -/
theorem isYangBaxterMap_sigmaOfWeakRC : IsYangBaxterMap (sigmaOfWeakRC star) := by
  rw [isYangBaxterMap_iff_components]
  intro a b c d x y z
  let σ := sigmaOfWeakRC star
  let xy := lAct σ x y
  let xcy := rAct σ x y
  let s := leftActMap σ xy (leftActMap σ xcy ⟨d, z⟩)
  have h_xy_s : star xy s.2 = some (leftActMap σ xcy ⟨d, z⟩) :=
    star_lAct_sigmaOfWeakRC star xy (lAct σ xcy z)
  have h_xy_x : star xy x = some ⟨c, xcy⟩ := star_lAct_sigmaOfWeakRC_self star x y
  have h_xcy_sub : star xcy (leftActMap σ xcy ⟨d, z⟩).2 = some ⟨d, z⟩ :=
    star_lAct_sigmaOfWeakRC star xcy z
  obtain ⟨xs, xyx, rhs1, h_xs, h_xyx, h_rhs1, h_eq1⟩ :=
    IsWeakRC.rc_law h_xy_x h_xy_s h_xcy_sub
  cases (star_lAct_sigmaOfWeakRC star x y).symm.trans h_xyx
  have hrhs1 : rhs1 = ⟨d, z⟩ := star_eq_of_total_eq h_eq1.symm
  rw [hrhs1] at h_rhs1
  have hxs : xs = leftActMap σ y ⟨d, z⟩ :=
    IsLeftInjectiveWeakRC.left_inj y h_rhs1 (star_lAct_sigmaOfWeakRC star y z)
  rw [hxs] at h_xs
  have h_yb1 : s = leftActMap σ x (leftActMap σ y ⟨d, z⟩) :=
    IsLeftInjectiveWeakRC.left_inj x h_xs (star_lAct_sigmaOfWeakRC star x (lAct σ y z))
  let yz := lAct σ y z
  let yzc := rAct σ y z
  let t := leftActMap σ x (leftActMap σ y ⟨d, z⟩)
  let x_yz_c := rAct σ x yz
  have h_xt : star x t.2 = some ⟨midVertex σ y z, yz⟩ := star_lAct_sigmaOfWeakRC star x yz
  have h_xxy : star x xy = some ⟨c, y⟩ := star_lAct_sigmaOfWeakRC star x y
  have h_yz_y : star yz y = some ⟨d, yzc⟩ := star_lAct_sigmaOfWeakRC_self star y z
  obtain ⟨qr, qp, rhs2, h_qr, h_qp, h_rhs2, h_eq2⟩ := IsWeakRC.rc_law h_xt h_xxy h_yz_y
  have hqp_eq : qp = ⟨midVertex σ y z, x_yz_c⟩ :=
    Option.some.inj (h_qp.symm.trans (star_lAct_sigmaOfWeakRC_self star x yz))
  cases hqp_eq
  have hrhs2 : rhs2 = ⟨d, yzc⟩ := star_eq_of_total_eq h_eq2.symm
  rw [hrhs2] at h_rhs2
  have hqr : qr = leftActMap σ x_yz_c ⟨d, yzc⟩ :=
    IsLeftInjectiveWeakRC.left_inj x_yz_c h_rhs2 (star_lAct_sigmaOfWeakRC star x_yz_c yzc)
  rw [hqr] at h_qr
  have h_xy_t : star xy t.2 = some (leftActMap σ xcy ⟨d, z⟩) := by
    change star xy (leftActMap σ x (leftActMap σ y ⟨d, z⟩)).2 = some (leftActMap σ xcy ⟨d, z⟩)
    rw [← h_yb1]; exact h_xy_s
  have h_yb2 := (total_eq_rAct_of_star_lAct star xy (lAct σ xcy z) h_xy_t h_qr).symm
  have h_st_x : star t.2 x = some ⟨midVertex σ y z, x_yz_c⟩ :=
    star_lAct_sigmaOfWeakRC_self star x yz
  have h_qr_r : star (lAct σ x_yz_c yzc) x_yz_c = some ⟨d, rAct σ x_yz_c yzc⟩ :=
    star_lAct_sigmaOfWeakRC_self star x_yz_c yzc
  obtain ⟨x_s, xy_s, rhs3, h_x_s', h_xy_s', h_rhs3, h_eq3⟩ :=
    IsWeakRC.rc_law h_qr h_st_x h_qr_r
  cases (star_lAct_sigmaOfWeakRC_self star x y).symm.trans h_x_s'
  cases h_xy_t.symm.trans h_xy_s'
  have h_rhs3' : rhs3 = ⟨d, rAct σ xcy z⟩ :=
    Option.some.inj (h_rhs3.symm.trans (star_lAct_sigmaOfWeakRC_self star xcy z))
  rw [h_rhs3'] at h_eq3
  exact ⟨h_yb1, h_yb2, costar_eq_of_total_eq h_eq3.symm⟩

end LND

end WeakRCToYBM

/-! ### 4. Bijectivity and converse lemmas (`lem:xxxx`, `lem:dualxxxx`, `cor:bab`, `lem:z_star`,
`lem:two_ways`) -/

section ConverseLemmas

variable {V : Type u} [Q : Quiver.{v} V] {R : HomRel (Paths V)} (hR : IsConversePresentation R)

/-- For every arrow `a : x ⟶ y`, `convStarTotal hR a - : Quiver.Star x → Quiver.Star y` is
bijective. -/
theorem convStarTotal_bijective {x y : V} (a : x ⟶ y) :
    Function.Bijective (fun s : Quiver.Star x ↦ convStarTotal hR a s.2) := by
  constructor
  · intro s₁ s₂ heq; dsimp only at heq
    by_cases h₁ : s₁ = ⟨y, a⟩
    · subst h₁
      by_cases h₂ : s₂ = ⟨y, a⟩
      · exact h₂.symm
      · have hspec := convStarTotal_spec hR a s₂.2 (fun he ↦ h₂ he.symm)
        change convStarTotal hR a a = convStarTotal hR a s₂.2 at heq
        rw [← heq, convStarTotal_self] at hspec
        obtain ⟨w, hw⟩ := hspec; exact absurd (convZ_iiib hR a s₂ w hw).1 h₂
    · by_cases h₂ : s₂ = ⟨y, a⟩
      · subst h₂
        have hspec := convStarTotal_spec hR a s₁.2 (fun he ↦ h₁ he.symm)
        change convStarTotal hR a s₁.2 = convStarTotal hR a a at heq
        rw [heq, convStarTotal_self] at hspec
        obtain ⟨w, hw⟩ := hspec; exact absurd (convZ_iiib hR a s₁ w hw).1 h₁
      · obtain ⟨w₁, hw₁⟩ := convStarTotal_spec hR a s₁.2 (fun he ↦ h₁ he.symm)
        obtain ⟨w₂, hw₂⟩ := convStarTotal_spec hR a s₂.2 (fun he ↦ h₂ he.symm)
        revert w₁ hw₁; generalize convStarTotal hR a s₁.2 = t₁ at heq ⊢; intro w₁ hw₁
        revert w₂ hw₂; generalize convStarTotal hR a s₂.2 = t₂ at heq ⊢; intro w₂ hw₂
        subst heq
        exact ((twoPath_eq_iff s₁.2 w₁ s₂.2 w₂).mp (hR.cond_i_unique _ _ _ hw₁ hw₂)).1
  · intro v
    by_cases hv : v = convZ hR a
    · exact ⟨⟨y, a⟩, by change convStarTotal hR a a = v; rw [convStarTotal_self, hv]⟩
    · obtain ⟨b, w, hba, hrel⟩ := convZ_iiia hR a v hv
      exact ⟨b, convStarTotal_eq_of_rel hR (fun he ↦ hba he.symm) hrel⟩

/-- For every arrow `a : x ⟶ y`, `convBulletTotal hR a - : Quiver.Costar y → Quiver.Costar x` is
bijective. -/
theorem convBulletTotal_bijective {x y : V} (a : x ⟶ y) :
    Function.Bijective (fun s : Quiver.Costar y ↦ convBulletTotal hR a s.2) := by
  constructor
  · intro s₁ s₂ heq; dsimp only at heq
    by_cases h₁ : s₁ = ⟨x, a⟩
    · subst h₁
      by_cases h₂ : s₂ = ⟨x, a⟩
      · exact h₂.symm
      · have hspec := convBulletTotal_spec hR a s₂.2 (fun he ↦ h₂ he.symm)
        change convBulletTotal hR a a = convBulletTotal hR a s₂.2 at heq
        rw [← heq, convBulletTotal_self] at hspec
        obtain ⟨w, hw⟩ := hspec; exact absurd (convZ'_iiib hR a s₂ w hw).1 h₂
    · by_cases h₂ : s₂ = ⟨x, a⟩
      · subst h₂
        have hspec := convBulletTotal_spec hR a s₁.2 (fun he ↦ h₁ he.symm)
        change convBulletTotal hR a s₁.2 = convBulletTotal hR a a at heq
        rw [heq, convBulletTotal_self] at hspec
        obtain ⟨w, hw⟩ := hspec; exact absurd (convZ'_iiib hR a s₁ w hw).1 h₁
      · obtain ⟨w₁, hw₁⟩ := convBulletTotal_spec hR a s₁.2 (fun he ↦ h₁ he.symm)
        obtain ⟨w₂, hw₂⟩ := convBulletTotal_spec hR a s₂.2 (fun he ↦ h₂ he.symm)
        revert w₁ hw₁; generalize convBulletTotal hR a s₁.2 = t₁ at heq ⊢; intro w₁ hw₁
        revert w₂ hw₂; generalize convBulletTotal hR a s₂.2 = t₂ at heq ⊢; intro w₂ hw₂
        subst heq
        exact ((twoPath_eq_iff w₁ s₁.2 w₂ s₂.2).mp (hR.cond_i_unique _ _ _ hw₁ hw₂)).2
  · intro v
    by_cases hv : v = convZ' hR a
    · exact ⟨⟨x, a⟩, by change convBulletTotal hR a a = v; rw [convBulletTotal_self, hv]⟩
    · obtain ⟨b, w, hba, hrel⟩ := convZ'_iiia hR a v hv
      exact ⟨b, convBulletTotal_eq_of_rel hR (fun he ↦ hba he.symm) hrel⟩

/-- Star-equivalence `Quiver.Star x ≃ Quiver.Star y` induced by `a : x ⟶ y`. -/
@[expose] noncomputable def convLeftEquiv {x y : V} (a : x ⟶ y) :
    Quiver.Star x ≃ Quiver.Star y :=
  Equiv.ofBijective (fun s : Quiver.Star x ↦ convStarTotal hR a s.2) (convStarTotal_bijective hR a)

@[simp, grind =] theorem convLeftEquiv_apply {x y : V} (a : x ⟶ y) (s : Quiver.Star x) :
    convLeftEquiv hR a s = convStarTotal hR a s.2 := rfl

/-- Costar-equivalence `Quiver.Costar y ≃ Quiver.Costar x` induced by `a : x ⟶ y`. -/
@[expose] noncomputable def convRightEquiv {x y : V} (a : x ⟶ y) :
    Quiver.Costar y ≃ Quiver.Costar x :=
  Equiv.ofBijective (fun s : Quiver.Costar y ↦ convBulletTotal hR a s.2)
    (convBulletTotal_bijective hR a)

@[simp, grind =] theorem convRightEquiv_apply {x y : V} (a : x ⟶ y) (s : Quiver.Costar y) :
    convRightEquiv hR a s = convBulletTotal hR a s.2 := rfl

private lemma convStarTotal_inj {x y z₁ z₂ : V} (a : x ⟶ y) {b₁ : x ⟶ z₁} {b₂ : x ⟶ z₂}
    (h : convStarTotal hR a b₁ = convStarTotal hR a b₂) : Quiver.Star.mk b₁ = Quiver.Star.mk b₂ :=
  (convStarTotal_bijective hR a).1 h

private lemma convStarTotal_congr_total {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    {x₁ : a₁ ⟶ b₁} {y₁ : a₁ ⟶ c₁} {x₂ : a₂ ⟶ b₂} {y₂ : a₂ ⟶ c₂}
    (hx : (Quiver.Total.mk a₁ b₁ x₁ : Quiver.Total V) = Quiver.Total.mk a₂ b₂ x₂)
    (hy : (Quiver.Total.mk a₁ c₁ y₁ : Quiver.Total V) = Quiver.Total.mk a₂ c₂ y₂) :
    (Quiver.Total.mk b₁ (convStarTotal hR x₁ y₁).1 (convStarTotal hR x₁ y₁).2 :
        Quiver.Total V) =
      Quiver.Total.mk b₂ (convStarTotal hR x₂ y₂).1 (convStarTotal hR x₂ y₂).2 := by
  obtain ⟨rfl, rfl, hx'⟩ := total_eq_star_and_costar _ _ hx
  obtain ⟨_, rfl, hy'⟩ := total_eq_star_and_costar _ _ hy
  obtain rfl : x₁ = x₂ := eq_of_heq hx'; obtain rfl : y₁ = y₂ := eq_of_heq hy'; rfl

private lemma convBulletTotal_congr_total {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    {x₁ : a₁ ⟶ c₁} {y₁ : b₁ ⟶ c₁} {x₂ : a₂ ⟶ c₂} {y₂ : b₂ ⟶ c₂}
    (hx : (Quiver.Total.mk a₁ c₁ x₁ : Quiver.Total V) = Quiver.Total.mk a₂ c₂ x₂)
    (hy : (Quiver.Total.mk b₁ c₁ y₁ : Quiver.Total V) = Quiver.Total.mk b₂ c₂ y₂) :
    (Quiver.Total.mk (convBulletTotal hR x₁ y₁).1 a₁ (convBulletTotal hR x₁ y₁).2 :
        Quiver.Total V) =
      Quiver.Total.mk (convBulletTotal hR x₂ y₂).1 a₂ (convBulletTotal hR x₂ y₂).2 := by
  obtain ⟨rfl, rfl, hx'⟩ := total_eq_star_and_costar _ _ hx
  obtain ⟨rfl, _, hy'⟩ := total_eq_star_and_costar _ _ hy
  obtain rfl : x₁ = x₂ := eq_of_heq hx'; obtain rfl : y₁ = y₂ := eq_of_heq hy'; rfl

private lemma convZ_congr_total {a₁ b₁ a₂ b₂ : V} {x₁ : a₁ ⟶ b₁} {x₂ : a₂ ⟶ b₂}
    (hx : (Quiver.Total.mk a₁ b₁ x₁ : Quiver.Total V) = Quiver.Total.mk a₂ b₂ x₂) :
    (Quiver.Total.mk b₁ (convZ hR x₁).1 (convZ hR x₁).2 : Quiver.Total V) =
      Quiver.Total.mk b₂ (convZ hR x₂).1 (convZ hR x₂).2 := by
  obtain ⟨rfl, rfl, hx'⟩ := total_eq_star_and_costar _ _ hx
  obtain rfl : x₁ = x₂ := eq_of_heq hx'; rfl

private lemma convBulletTotal_self_congr {a : V} {s₁ s₂ : Quiver.Star a} (h : s₁ = s₂) :
    convBulletTotal hR s₁.2 s₁.2 = convBulletTotal hR s₂.2 s₂.2 := by subst h; rfl

private lemma convStarTotal_self_congr {a : V} {s₁ s₂ : Quiver.Costar a} (h : s₁ = s₂) :
    convStarTotal hR s₁.2 s₁.2 = convStarTotal hR s₂.2 s₂.2 := by subst h; rfl

/-- Lemma (`lem:xxxx`): `(a ⋆' b) •' (b ⋆' a) = a` for all co-initial `a, b`. -/
theorem convStarTotal_bulletTotal_self {x y w : V} (a : x ⟶ y) (b : x ⟶ w) :
    convBulletTotal hR (convStarTotal hR a b).2
      (Quiver.homOfEq (convStarTotal hR b a).2 rfl (convStarTotal_target_eq hR a b).symm) =
    Quiver.Costar.mk a := by
  by_cases hab : Quiver.Star.mk a = Quiver.Star.mk b
  · obtain ⟨rfl, ha⟩ := Sigma.mk.inj hab; obtain rfl : a = b := eq_of_heq ha
    simp only [Quiver.homOfEq_rfl]
    rw [convBulletTotal_self_congr hR (convStarTotal_self hR a)]
    let z := convZ hR a
    obtain ⟨u, hu⟩ := (convBulletTotal_bijective hR z.2).2 ⟨x, a⟩; dsimp only at hu
    have huz : u = ⟨y, z.2⟩ := by
      by_contra hne
      obtain ⟨w', hw'⟩ := convBulletTotal_spec hR z.2 u.2 (fun he ↦ hne he.symm)
      revert w' hw'; rw [hu]; intro w' hw'
      have h3 := convZ_iiib hR a ⟨u.1, w'⟩ u.2 hw'
      have hfst : u.1 = y := congrArg Sigma.fst h3.1; exact hne (Sigma.ext hfst h3.2)
    rw [huz] at hu; exact hu
  · obtain ⟨hd, hrel⟩ := convStarTotal_symm_rel hR a b hab
    let ab := (convStarTotal hR a b).2
    let ba := Quiver.homOfEq (convStarTotal hR b a).2 rfl hd.symm
    have hne : Quiver.Costar.mk ab ≠ Quiver.Costar.mk ba := by
      intro heq; obtain ⟨rfl, hab'⟩ := Sigma.mk.inj heq
      have hba_eq : ba = ab := (eq_of_heq hab').symm
      have hrel' : SymRel R ((Paths.of V).map a ≫ (Paths.of V).map ab)
          ((Paths.of V).map b ≫ (Paths.of V).map ab) := by
        change SymRel R ((Paths.of V).map a ≫ (Paths.of V).map ab)
          ((Paths.of V).map b ≫ (Paths.of V).map ba) at hrel
        rwa [hba_eq] at hrel
      have hiv := conv_iv_op hR ab (rfl : x = x) hrel'
      exact hab (by obtain ⟨_, ha⟩ := Sigma.mk.inj (hiv.1.trans hiv.2.symm); rw [eq_of_heq ha])
    exact convBulletTotal_eq_of_rel hR hne hrel

/-- Lemma (`lem:dualxxxx`): `(a •' b) ⋆' (b •' a) = a` for all co-terminal `a, b`. -/
theorem convBulletTotal_starTotal_self {x y w : V} (a : x ⟶ y) (b : w ⟶ y) :
    convStarTotal hR (convBulletTotal hR a b).2
      (Quiver.homOfEq (convBulletTotal hR b a).2 (convBulletTotal_source_eq hR a b).symm rfl) =
    Quiver.Star.mk a := by
  by_cases hab : Quiver.Costar.mk a = Quiver.Costar.mk b
  · obtain ⟨rfl, ha⟩ := Sigma.mk.inj hab; obtain rfl : a = b := eq_of_heq ha
    simp only [Quiver.homOfEq_rfl]
    rw [convStarTotal_self_congr hR (convBulletTotal_self hR a)]
    let z' := convZ' hR a
    obtain ⟨u, hu⟩ := (convStarTotal_bijective hR z'.2).2 ⟨y, a⟩; dsimp only at hu
    have huz : u = ⟨x, z'.2⟩ := by
      by_contra hne
      obtain ⟨w', hw'⟩ := convStarTotal_spec hR z'.2 u.2 (fun he ↦ hne he.symm)
      revert w' hw'; rw [hu]; intro w' hw'
      have h3 := convZ'_iiib hR a ⟨u.1, w'⟩ u.2 hw'
      have hfst : u.1 = x := congrArg Sigma.fst h3.1; exact hne (Sigma.ext hfst h3.2)
    rw [huz] at hu; exact hu
  · obtain ⟨hd, hrel⟩ := convBulletTotal_symm_rel hR a b hab
    let ab := (convBulletTotal hR a b).2
    let ba := Quiver.homOfEq (convBulletTotal hR b a).2 hd.symm rfl
    have hne : Quiver.Star.mk ab ≠ Quiver.Star.mk ba := by
      intro heq; obtain ⟨rfl, hab'⟩ := Sigma.mk.inj heq
      have hba_eq : ba = ab := (eq_of_heq hab').symm
      have hrel' : SymRel R ((Paths.of V).map ab ≫ (Paths.of V).map a)
          ((Paths.of V).map ab ≫ (Paths.of V).map b) := by
        change SymRel R ((Paths.of V).map ab ≫ (Paths.of V).map a)
          ((Paths.of V).map ba ≫ (Paths.of V).map b) at hrel
        rwa [hba_eq] at hrel
      have hiv := conv_iv hR ab (rfl : y = y) hrel'
      exact hab (by obtain ⟨_, ha⟩ := Sigma.mk.inj (hiv.1.trans hiv.2.symm); rw [eq_of_heq ha])
    exact convStarTotal_eq_of_rel hR hne hrel

/-- Intermediate vertex `(x ⇀ y).1` for `converseYBM`. -/
@[expose] noncomputable def convLActMid {x y z : V} (a : x ⟶ y) (b : y ⟶ z) : V :=
  ((convLeftEquiv hR a).symm ⟨z, b⟩).1

/-- Left action `a ⇀ b := (a ⋆' - )⁻¹(b)` for `converseYBM`. -/
@[expose] noncomputable def convLAct {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    x ⟶ convLActMid hR a b :=
  ((convLeftEquiv hR a).symm ⟨z, b⟩).2

private lemma convStarTotal_convLAct {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    convStarTotal hR a (convLAct hR a b) = ⟨z, b⟩ :=
  (convLeftEquiv hR a).apply_symm_apply ⟨z, b⟩

/-- Right action `a ↼ b := (a ⇀ b) ⋆' a` for `converseYBM`. -/
@[expose] noncomputable def convRAct {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    convLActMid hR a b ⟶ z :=
  Quiver.homOfEq (convStarTotal hR (convLAct hR a b) a).2 rfl (by
    have h1 := convStarTotal_target_eq hR (convLAct hR a b) a
    have h2 : convStarTotal hR a (convLAct hR a b) = ⟨z, b⟩ :=
      (convLeftEquiv hR a).apply_symm_apply ⟨z, b⟩
    rwa [h2] at h1)

private lemma convStarTotal_convLAct_self {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    convStarTotal hR (convLAct hR a b) a = ⟨z, convRAct hR a b⟩ := by
  dsimp [convRAct]; exact (star_mk_homOfEq _ _).symm

/-- Corollary (`cor:bab`): `b •' (a ↼ b) = a` for composable `a : x ⟶ y`, `b : y ⟶ z`. -/
theorem convBulletTotal_rAct {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    convBulletTotal hR b (convRAct hR a b) = Quiver.Costar.mk a := by
  have h1 := convStarTotal_bulletTotal_self hR a (convLAct hR a b)
  have hx : (Quiver.Total.mk y (convStarTotal hR a (convLAct hR a b)).1
        (convStarTotal hR a (convLAct hR a b)).2 : Quiver.Total V) = Quiver.Total.mk y z b := by
    rw [convStarTotal_convLAct hR a b]
  have hy : (Quiver.Total.mk (convLActMid hR a b) (convStarTotal hR a (convLAct hR a b)).1
        (Quiver.homOfEq (convStarTotal hR (convLAct hR a b) a).2 rfl
          (convStarTotal_target_eq hR a (convLAct hR a b)).symm) : Quiver.Total V) =
      Quiver.Total.mk (convLActMid hR a b) z (convRAct hR a b) :=
    (total_mk_homOfEq_right _ _).trans (by rw [convStarTotal_convLAct_self hR a b])
  exact (costar_eq_of_total_eq (convBulletTotal_congr_total hR hx hy)).symm.trans h1

/-- Lemma (`lem:z_star`): if `z_{a ⋆' b} = z_{b ⋆' a}` in `Quiver.Total V`, then `a ⋆' b` and
`b ⋆' a` coincide in `Quiver.Total V`. -/
theorem convStarTotal_eq_of_convZ_eq {x y w : V} (a : x ⟶ y) (b : x ⟶ w)
    (hz : (Quiver.Total.mk (convStarTotal hR a b).1 (convZ hR (convStarTotal hR a b).2).1
        (convZ hR (convStarTotal hR a b).2).2 : Quiver.Total V) =
      Quiver.Total.mk (convStarTotal hR b a).1 (convZ hR (convStarTotal hR b a).2).1
        (convZ hR (convStarTotal hR b a).2).2) :
    (Quiver.Total.mk y (convStarTotal hR a b).1 (convStarTotal hR a b).2 : Quiver.Total V) =
      Quiver.Total.mk w (convStarTotal hR b a).1 (convStarTotal hR b a).2 := by
  have h1 := convStarTotal_bulletTotal_self hR (convStarTotal hR a b).2 (convStarTotal hR a b).2
  have h2 := convStarTotal_bulletTotal_self hR (convStarTotal hR b a).2 (convStarTotal hR b a).2
  simp only [Quiver.homOfEq_rfl] at h1 h2
  rw [convBulletTotal_self_congr hR (convStarTotal_self hR _)] at h1 h2
  have hcb := convBulletTotal_congr_total hR hz hz
  rw [h1, h2] at hcb
  exact hcb

private lemma symRel_twoPath_congr {x m₁ m₁' m₂ y : V} {a₁ : x ⟶ m₁} {a₁' : x ⟶ m₁'}
    {v₁ : m₁ ⟶ y} {b : x ⟶ m₂} {w : m₂ ⟶ y} (hm : m₁ = m₁') (ha : a₁ ≍ a₁')
    (h : SymRel R ((Paths.of V).map a₁ ≫ (Paths.of V).map v₁)
      ((Paths.of V).map b ≫ (Paths.of V).map w)) :
    SymRel R ((Paths.of V).map a₁' ≫ (Paths.of V).map (Quiver.homOfEq v₁ hm rfl))
      ((Paths.of V).map b ≫ (Paths.of V).map w) := by
  subst hm; obtain rfl : a₁ = a₁' := eq_of_heq ha; exact h

private lemma convStarTotal_cond_v {lam : V} (a b c : Quiver.Star lam)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Quiver.Total.mk (convStarTotal hR a.2 b.2).1
        (convStarTotal hR (convStarTotal hR a.2 b.2).2 (convStarTotal hR a.2 c.2).2).1
        (convStarTotal hR (convStarTotal hR a.2 b.2).2 (convStarTotal hR a.2 c.2).2).2 :
        Quiver.Total V) =
      Quiver.Total.mk (convStarTotal hR b.2 a.2).1
        (convStarTotal hR (convStarTotal hR b.2 a.2).2 (convStarTotal hR b.2 c.2).2).1
        (convStarTotal hR (convStarTotal hR b.2 a.2).2 (convStarTotal hR b.2 c.2).2).2 := by
  obtain ⟨hd1, rel_ab⟩ := convStarTotal_symm_rel hR a.2 b.2 hab
  obtain ⟨hd2, rel_ac⟩ := convStarTotal_symm_rel hR a.2 c.2 hac
  obtain ⟨hd3, rel_bc⟩ := convStarTotal_symm_rel hR b.2 c.2 hbc
  have hne_ab_ac : Quiver.Star.mk (convStarTotal hR a.2 b.2).2 ≠
      Quiver.Star.mk (convStarTotal hR a.2 c.2).2 := fun heq ↦ hbc (convStarTotal_inj hR a.2 heq)
  have hne_ba_bc : Quiver.Star.mk (convStarTotal hR b.2 a.2).2 ≠
      Quiver.Star.mk (convStarTotal hR b.2 c.2).2 := fun heq ↦ hac (convStarTotal_inj hR b.2 heq)
  obtain ⟨hd4, rel_4⟩ :=
    convStarTotal_symm_rel hR (convStarTotal hR a.2 b.2).2 (convStarTotal hR a.2 c.2).2 hne_ab_ac
  obtain ⟨d₅, ba_bc, bc_ba, hrel5, htot⟩ :=
    hR.cond_v a b c hab hac hbc rel_ab rel_ac rel_bc rel_4
  rw [htot]
  have hrel5' : SymRel R ((Paths.of V).map (convStarTotal hR b.2 a.2).2 ≫
        (Paths.of V).map (Quiver.homOfEq ba_bc hd1 rfl))
      ((Paths.of V).map (convStarTotal hR b.2 c.2).2 ≫ (Paths.of V).map bc_ba) :=
    symRel_twoPath_congr hd1 (Quiver.homOfEq_heq _ _ _) hrel5
  rw [convStarTotal_eq_of_rel hR hne_ba_bc hrel5']
  exact (total_mk_homOfEq_left ba_bc hd1).symm

/-- Lemma (`lem:two_ways`): for distinct co-initial `a ≠ b`, `(a ⋆ b) ⋆ z_a = z_{b ⋆ a}` in
`Quiver.Total V`. -/
theorem convStarTotal_convZ_eq {x y w : V} (a : x ⟶ y) (b : x ⟶ w)
    (hab : Quiver.Star.mk a ≠ Quiver.Star.mk b) :
    (Quiver.Total.mk (convStarTotal hR a b).1
        (convStarTotal hR (convStarTotal hR a b).2 (convZ hR a).2).1
        (convStarTotal hR (convStarTotal hR a b).2 (convZ hR a).2).2 : Quiver.Total V) =
      Quiver.Total.mk (convStarTotal hR b a).1
        (convZ hR (convStarTotal hR b a).2).1 (convZ hR (convStarTotal hR b a).2).2 := by
  have hd : (convStarTotal hR a b).1 = (convStarTotal hR b a).1 := convStarTotal_target_eq hR a b
  let d := (convStarTotal hR a b).1
  let ab : y ⟶ d := (convStarTotal hR a b).2
  let ba : w ⟶ d := Quiver.homOfEq (convStarTotal hR b a).2 rfl hd.symm
  have hba_eq : (Quiver.Total.mk w d ba : Quiver.Total V) =
      Quiver.Total.mk w (convStarTotal hR b a).1 (convStarTotal hR b a).2 :=
    total_mk_homOfEq_right _ hd.symm
  have hzba_eq : (Quiver.Total.mk d (convZ hR ba).1 (convZ hR ba).2 : Quiver.Total V) =
      Quiver.Total.mk (convStarTotal hR b a).1 (convZ hR (convStarTotal hR b a).2).1
        (convZ hR (convStarTotal hR b a).2).2 := convZ_congr_total hR hba_eq
  suffices h : convStarTotal hR ab (convZ hR a).2 = convZ hR ba by
    exact (by rw [h] : (Quiver.Total.mk d (convStarTotal hR ab (convZ hR a).2).1
        (convStarTotal hR ab (convZ hR a).2).2 : Quiver.Total V) =
      Quiver.Total.mk d (convZ hR ba).1 (convZ hR ba).2).trans hzba_eq
  have h_zab_ne_ba : convZ hR ab ≠ convZ hR ba := by
    intro hzeq
    have hzeq_tot : (Quiver.Total.mk d (convZ hR ab).1 (convZ hR ab).2 : Quiver.Total V) =
        Quiver.Total.mk (convStarTotal hR b a).1 (convZ hR (convStarTotal hR b a).2).1
          (convZ hR (convStarTotal hR b a).2).2 :=
      (by rw [hzeq] : (Quiver.Total.mk d (convZ hR ab).1 (convZ hR ab).2 : Quiver.Total V) =
        Quiver.Total.mk d (convZ hR ba).1 (convZ hR ba).2).trans hzba_eq
    obtain ⟨hyw, _, hba_ab⟩ :=
      total_eq_star_and_costar _ _ (convStarTotal_eq_of_convZ_eq hR a b hzeq_tot)
    cases hyw
    obtain ⟨hd', rel_ab⟩ := convStarTotal_symm_rel hR a b hab
    have hba_eq' : Quiver.homOfEq (convStarTotal hR b a).2 rfl hd'.symm = ab :=
      eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans hba_ab.symm)
    have hrel' : SymRel R ((Paths.of V).map a ≫ (Paths.of V).map ab)
        ((Paths.of V).map b ≫ (Paths.of V).map ab) := by
      change SymRel R ((Paths.of V).map a ≫ (Paths.of V).map ab)
        ((Paths.of V).map b ≫ (Paths.of V).map (Quiver.homOfEq _ rfl hd'.symm)) at rel_ab
      rwa [hba_eq'] at rel_ab
    have hiv := conv_iv_op hR ab (rfl : x = x) hrel'
    exact hab (by
      obtain ⟨_, ha⟩ := Sigma.mk.inj (hiv.1.trans hiv.2.symm); rw [eq_of_heq ha])
  have h_zab_eq : convZ hR ab = convStarTotal hR ba (convZ hR b).2 := by
    obtain ⟨v, hv⟩ := (convStarTotal_bijective hR ba).2 (convZ hR ab)
    obtain ⟨c, hc⟩ := (convStarTotal_bijective hR b).2 v
    change convStarTotal hR ba v.2 = convZ hR ab at hv
    change convStarTotal hR b c.2 = v at hc
    by_cases hca : c = ⟨y, a⟩
    · subst hca
      have hv_eq : v = ⟨d, ba⟩ :=
        hc.symm.trans (star_mk_homOfEq (convStarTotal hR b a).2 hd.symm).symm
      rw [hv_eq, convStarTotal_self] at hv; exact absurd hv.symm h_zab_ne_ba
    · by_cases hcb : c = ⟨w, b⟩
      · subst hcb; rw [← hc, convStarTotal_self] at hv; exact hv.symm
      · have hv_tot := convStarTotal_cond_v hR ⟨y, a⟩ ⟨w, b⟩ c hab
          (fun he ↦ hca he.symm) (fun he ↦ hcb he.symm)
        have hba_bc : convStarTotal hR ba v.2 = convStarTotal hR ab (convStarTotal hR a c.2).2 :=
          star_eq_of_total_eq (hv_tot.trans
            (convStarTotal_congr_total hR hba_eq (by rw [hc])).symm).symm
        rw [hv, ← convStarTotal_self hR ab] at hba_bc
        exact absurd (convStarTotal_inj hR a (convStarTotal_inj hR ab hba_bc).symm) hcb
  obtain ⟨u, hu⟩ := (convStarTotal_bijective hR ba).2 (convStarTotal hR ab (convZ hR a).2)
  obtain ⟨c, hc⟩ := (convStarTotal_bijective hR b).2 u
  change convStarTotal hR ba u.2 = convStarTotal hR ab (convZ hR a).2 at hu
  change convStarTotal hR b c.2 = u at hc
  by_cases hca : c = ⟨y, a⟩
  · subst hca
    have hu_eq : u = ⟨d, ba⟩ :=
      hc.symm.trans (star_mk_homOfEq (convStarTotal hR b a).2 hd.symm).symm
    rw [hu_eq, convStarTotal_self] at hu; exact hu.symm
  · by_cases hcb : c = ⟨w, b⟩
    · subst hcb
      rw [← hc, convStarTotal_self, ← h_zab_eq, ← convStarTotal_self hR ab] at hu
      have heq_za := convStarTotal_inj hR ab hu
      rw [← convStarTotal_self hR a] at heq_za
      exact absurd (convStarTotal_inj hR a heq_za).symm hab
    · have hv_tot := convStarTotal_cond_v hR ⟨y, a⟩ ⟨w, b⟩ c hab
        (fun he ↦ hca he.symm) (fun he ↦ hcb he.symm)
      have hba_bc : convStarTotal hR ba u.2 = convStarTotal hR ab (convStarTotal hR a c.2).2 :=
        star_eq_of_total_eq (hv_tot.trans
          (convStarTotal_congr_total hR hba_eq (by rw [hc])).symm).symm
      rw [hu] at hba_bc
      have heq_ac := convStarTotal_inj hR ab hba_bc
      rw [← convStarTotal_self hR a] at heq_ac
      exact absurd (convStarTotal_inj hR a heq_ac.symm) hca

/-- `(V, convStar' hR)` is a weak RC-system. -/
theorem convStar'_isWeakRC : IsWeakRC (convStar' hR) where
  symm _ _ _ _ _ := Iff.rfl
  target_eq _ _ _ _ _ _ _ h1 h2 := by
    simp only [convStar'_apply, Option.some.injEq] at h1 h2
    rw [← h1, ← h2]; exact convStarTotal_target_eq hR _ _
  rc_law lam b c d x y z xy xz lhs hxy hxz hlhs := by
    simp only [convStar'_apply, Option.some.injEq] at hxy hxz hlhs; subst hxy hxz hlhs
    refine ⟨convStarTotal hR y z, convStarTotal hR y x,
      convStarTotal hR (convStarTotal hR y x).2 (convStarTotal hR y z).2, rfl, rfl, rfl, ?_⟩
    by_cases hxy_eq : Quiver.Star.mk x = Quiver.Star.mk y
    · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hxy_eq; obtain rfl : x = y := eq_of_heq hx; rfl
    · by_cases hxz_eq : Quiver.Star.mk x = Quiver.Star.mk z
      · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hxz_eq; obtain rfl : x = z := eq_of_heq hx
        rw [convStarTotal_self, convStarTotal_self]; exact convStarTotal_convZ_eq hR x y hxy_eq
      · by_cases hyz_eq : Quiver.Star.mk y = Quiver.Star.mk z
        · obtain ⟨rfl, hy⟩ := Sigma.mk.inj hyz_eq; obtain rfl : y = z := eq_of_heq hy
          rw [convStarTotal_self, convStarTotal_self]
          exact (convStarTotal_convZ_eq hR y x (Ne.symm hxy_eq)).symm
        · exact convStarTotal_cond_v hR ⟨b, x⟩ ⟨c, y⟩ ⟨d, z⟩ hxy_eq hxz_eq hyz_eq

/-- `(V, convStar' hR)` is left-non-degenerate. -/
theorem convStar'_isLeftNondegenerateWeakRC : IsLeftNondegenerateWeakRC (convStar' hR) where
  bijective_leftAct _ _ x :=
    ⟨fun s ↦ convStarTotal hR x s.2, convStarTotal_bijective hR x, fun _ ↦ rfl⟩

end ConverseLemmas

/-! ### 5. Main converse theorem (`thm:converse`) and dual co-RC characterization -/

section ConverseTheorem

variable {V : Type u} [Q : Quiver.{v} V] {R : HomRel (Paths V)} (hR : IsConversePresentation R)

/-- The quiver-theoretic Yang--Baxter map `σ(a | b) = (a ⇀ b) | (a ↼ b)` constructed from a
converse presentation `(V, R)`. -/
@[expose] noncomputable def converseYBM : FixedHom (tensor Q Q) (tensor Q Q) where
  toFun {_ _} t :=
    ⟨convLActMid hR t.fst t.snd, convLAct hR t.fst t.snd, convRAct hR t.fst t.snd⟩

@[simp, grind =] theorem midVertex_converseYBM {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    midVertex (converseYBM hR) a b = convLActMid hR a b := rfl

@[simp, grind =] theorem lAct_converseYBM {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    lAct (converseYBM hR) a b = convLAct hR a b := rfl

@[simp, grind =] theorem rAct_converseYBM {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    rAct (converseYBM hR) a b = convRAct hR a b := rfl

@[simp, grind =] theorem leftActMap_converseYBM {x y : V} (a : x ⟶ y) (s : Quiver.Star y) :
    leftActMap (converseYBM hR) a s = (convLeftEquiv hR a).symm s := rfl

private lemma sigmaOfWeakRC_convStar'_eq_converseYBM :
    let _ := convStar'_isWeakRC hR
    let _ := convStar'_isLeftNondegenerateWeakRC hR
    converseYBM hR = sigmaOfWeakRC (convStar' hR) := by
  let _ : IsWeakRC (convStar' hR) := convStar'_isWeakRC hR
  let _ : IsLeftNondegenerateWeakRC (convStar' hR) := convStar'_isLeftNondegenerateWeakRC hR
  rw [FixedHom.ext_iff']; intro x z ⟨y, a, b⟩
  change (⟨convLActMid hR a b, convLAct hR a b, convRAct hR a b⟩ : TensorHom Q Q x z) =
    ⟨midVertex (sigmaOfWeakRC (convStar' hR)) a b,
      lAct (sigmaOfWeakRC (convStar' hR)) a b, rAct (sigmaOfWeakRC (convStar' hR)) a b⟩
  have hst := star_lAct_sigmaOfWeakRC (convStar' hR) a b
  rw [convStar'_apply, Option.some.injEq] at hst
  have hmk : Quiver.Star.mk (convLAct hR a b) =
      Quiver.Star.mk (lAct (sigmaOfWeakRC (convStar' hR)) a b) :=
    convStarTotal_inj hR a ((convStarTotal_convLAct hR a b).trans hst.symm)
  have hr2 := star_lAct_sigmaOfWeakRC_self (convStar' hR) a b
  rw [convStar'_apply, Option.some.injEq] at hr2
  obtain ⟨hm, hl⟩ := Sigma.mk.inj hmk
  refine TensorHom.ext hm hl ?_
  have h_tot := convStarTotal_congr_left hR hmk a
  rw [convStarTotal_convLAct_self hR a b, hr2] at h_tot
  exact (total_eq_star_and_costar _ _ h_tot).2.2

/-- `converseYBM hR` satisfies the quiver-theoretic Yang--Baxter equation. -/
theorem isYangBaxterMap_converseYBM : IsYangBaxterMap (converseYBM hR) := by
  let _ : IsWeakRC (convStar' hR) := convStar'_isWeakRC hR
  let _ : IsLeftNondegenerateWeakRC (convStar' hR) := convStar'_isLeftNondegenerateWeakRC hR
  rw [sigmaOfWeakRC_convStar'_eq_converseYBM hR]
  exact isYangBaxterMap_sigmaOfWeakRC (convStar' hR)

/-- `converseYBM hR` is involutive. -/
theorem isInvolutive_converseYBM : IsInvolutive (converseYBM hR) := by
  rw [isInvolutive_iff_components]; intro x y z a b
  have hi1 : leftActMap (converseYBM hR) (lAct (converseYBM hR) a b)
      ⟨z, rAct (converseYBM hR) a b⟩ = ⟨y, a⟩ := by
    rw [leftActMap_converseYBM, lAct_converseYBM, rAct_converseYBM]
    exact (convLeftEquiv hR (convLAct hR a b)).symm_apply_eq.mpr
      (convStarTotal_convLAct_self hR a b).symm
  refine ⟨hi1, ?_⟩
  let a' := convLAct hR a b
  let b' := convRAct hR a b
  have htot := convStarTotal_congr_left hR
    (show Quiver.Star.mk (convLAct hR a' b') = Quiver.Star.mk a from hi1) a'
  have hr1 := convStarTotal_convLAct_self hR a' b'
  change convStarTotal hR (convLAct hR a' b') a' = ⟨z, rAct (converseYBM hR) a' b'⟩ at hr1
  rw [hr1, convStarTotal_convLAct hR a b] at htot
  exact costar_eq_of_total_eq htot

/-- `converseYBM hR` is left-non-degenerate. -/
theorem isLeftNondegenerate_converseYBM : IsLeftNondegenerate (converseYBM hR) := fun _ _ a ↦ by
  rw [show leftActMap (converseYBM hR) a = (convLeftEquiv hR a).symm from rfl]
  exact (convLeftEquiv hR a).symm.bijective

private lemma convRAct_convBulletTotal {x y z : V} (b : y ⟶ z) (v : x ⟶ z) :
    rightActMap (converseYBM hR) b (convBulletTotal hR b v) = ⟨x, v⟩ := by
  let u := convBulletTotal hR b v
  have hd := convBulletTotal_source_eq hR b v
  let u' : u.1 ⟶ x := Quiver.homOfEq (convBulletTotal hR v b).2 hd.symm rfl
  have h1 : convStarTotal hR u.2 u' = ⟨z, b⟩ := convBulletTotal_starTotal_self hR b v
  have h2 : convStarTotal hR (convBulletTotal hR v b).2
      (Quiver.homOfEq u.2 hd rfl) = ⟨z, v⟩ := convBulletTotal_starTotal_self hR v b
  have hl_eq : Quiver.Star.mk (convLAct hR u.2 b) = Quiver.Star.mk u' :=
    convStarTotal_inj hR u.2 ((convStarTotal_convLAct hR u.2 b).trans h1.symm)
  obtain ⟨hm, hl⟩ := Sigma.mk.inj hl_eq
  have h_arg1 : (Quiver.Total.mk u.1 (convLActMid hR u.2 b) (convLAct hR u.2 b) :
        Quiver.Total V) = Quiver.Total.mk (convBulletTotal hR v b).1 x (convBulletTotal hR v b).2 :=
    (total_eq_of_heq rfl hm hl).trans (total_mk_homOfEq_left (convBulletTotal hR v b).2 hd.symm)
  have h_tot := convStarTotal_congr_total hR h_arg1 (total_mk_homOfEq_left u.2 hd).symm
  rw [convStarTotal_convLAct_self hR u.2 b, h2] at h_tot
  exact costar_eq_of_total_eq h_tot

/-- `converseYBM hR` is right-non-degenerate. -/
theorem isRightNondegenerate_converseYBM : IsRightNondegenerate (converseYBM hR) := by
  intro y z b
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s : Quiver.Costar z ↦ convBulletTotal hR b s.2, ?_, ?_⟩
  · intro ⟨x, a⟩; exact convBulletTotal_rAct hR a b
  · intro ⟨x, v⟩; exact convRAct_convBulletTotal hR b v

/-- `converseYBM hR` is non-degenerate. -/
theorem isNondegenerate_converseYBM : IsNondegenerate (converseYBM hR) :=
  ⟨isLeftNondegenerate_converseYBM hR, isRightNondegenerate_converseYBM hR⟩

private lemma symRel_twoPath_star_eq {x y₁ y₂ z : V} {a₁ : x ⟶ y₁} {a₂ : x ⟶ y₂}
    {s₁ : Quiver.Star y₁} {s₂ : Quiver.Star y₂} (hd : s₁.1 = s₂.1)
    (hrel : SymRel R ((Paths.of V).map a₁ ≫ (Paths.of V).map s₁.2)
      ((Paths.of V).map a₂ ≫ (Paths.of V).map (Quiver.homOfEq s₂.2 rfl hd.symm)))
    {v₁ : y₁ ⟶ z} {v₂ : y₂ ⟶ z} (hs₁ : s₁ = ⟨z, v₁⟩) (hs₂ : s₂ = ⟨z, v₂⟩) :
    SymRel R ((Paths.of V).map a₁ ≫ (Paths.of V).map v₁)
      ((Paths.of V).map a₂ ≫ (Paths.of V).map v₂) := by subst hs₁ hs₂; exact hrel

private lemma structCat_toQuotient_sound {x y z : V} (a : x ⟶ y) (b : y ⟶ z) :
    (Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor).map a ≫
        (Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor).map b =
      (Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor).map
          (lAct (converseYBM hR) a b) ≫
        (Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor).map
          (rAct (converseYBM hR) a b) := by
  let a' := convLAct hR a b; let b' := convRAct hR a b
  change (CategoryTheory.Quotient.functor R).map ((Paths.of V).map a) ≫
      (CategoryTheory.Quotient.functor R).map ((Paths.of V).map b) =
    (CategoryTheory.Quotient.functor R).map ((Paths.of V).map a') ≫
      (CategoryTheory.Quotient.functor R).map ((Paths.of V).map b')
  rw [← Functor.map_comp, ← Functor.map_comp]
  by_cases ha : Quiver.Star.mk a = Quiver.Star.mk a'
  · have h_tot := convStarTotal_congr_left hR ha a
    rw [convStarTotal_congr_right hR a ha, convStarTotal_convLAct hR a b,
      convStarTotal_convLAct_self hR a b] at h_tot
    rw [(twoPath_eq_iff a b a' b').mpr ⟨ha, costar_eq_of_total_eq h_tot⟩]
  · obtain ⟨hd, hrel⟩ := convStarTotal_symm_rel hR a a' ha
    have hrel' := symRel_twoPath_star_eq hd hrel
      (convStarTotal_convLAct hR a b) (convStarTotal_convLAct_self hR a b)
    exact hrel'.elim (fun hr ↦ CategoryTheory.Quotient.sound R hr)
      (fun hr ↦ (CategoryTheory.Quotient.sound R hr).symm)

private lemma structCat_comp_congr {x m₁ m₂ y : V} {b₁ : x ⟶ m₁} {w₁ : m₁ ⟶ y}
    {b₂ : x ⟶ m₂} {w₂ : m₂ ⟶ y} (hb : Quiver.Star.mk b₁ = Quiver.Star.mk b₂)
    (hw : (Quiver.Total.mk m₁ y w₁ : Quiver.Total V) = Quiver.Total.mk m₂ y w₂) :
    (StructCat.of (converseYBM hR)).map b₁ ≫ (StructCat.of (converseYBM hR)).map w₁ =
      (StructCat.of (converseYBM hR)).map b₂ ≫ (StructCat.of (converseYBM hR)).map w₂ := by
  obtain ⟨rfl, hb'⟩ := Sigma.mk.inj hb; obtain rfl : b₁ = b₂ := eq_of_heq hb'
  obtain ⟨_, _, hw'⟩ := total_eq_star_and_costar _ _ hw; obtain rfl : w₁ = w₂ := eq_of_heq hw'; rfl

private lemma quotient_toStructCat_sound {X Y : Paths V} (p q : X ⟶ Y) (h : R p q) :
    (Paths.lift (StructCat.of (converseYBM hR))).map p =
      (Paths.lift (StructCat.of (converseYBM hR))).map q := by
  let x : V := X; let y : V := Y
  have hpq : R (p : (Paths.of V).obj x ⟶ (Paths.of V).obj y) q := h
  obtain ⟨m₁, m₂, a, v, b, w, hp, hq⟩ := hR.cond_i_len hpq
  subst hp hq
  have hrel : SymRel R ((Paths.of V).map a ≫ (Paths.of V).map v)
      ((Paths.of V).map b ≫ (Paths.of V).map w) := Or.inl hpq
  change (Paths.lift (StructCat.of (converseYBM hR))).map
      ((Paths.of V).map a ≫ (Paths.of V).map v) =
    (Paths.lift (StructCat.of (converseYBM hR))).map ((Paths.of V).map b ≫ (Paths.of V).map w)
  rw [Functor.map_comp, Functor.map_comp]
  change (StructCat.of (converseYBM hR)).map a ≫ (StructCat.of (converseYBM hR)).map v =
    (StructCat.of (converseYBM hR)).map b ≫ (StructCat.of (converseYBM hR)).map w
  by_cases hab : Quiver.Star.mk a = Quiver.Star.mk b
  · obtain ⟨hm, ha⟩ := Sigma.mk.inj hab; subst hm; obtain rfl : a = b := eq_of_heq ha
    have hiv := conv_iv hR a (rfl : y = y) hrel
    obtain rfl : v = w := eq_of_heq (Sigma.mk.inj (hiv.1.trans hiv.2.symm)).2; rfl
  · have hv_eq : convStarTotal hR a b = ⟨y, v⟩ := convStarTotal_eq_of_rel hR hab hrel
    have hw_eq : convStarTotal hR b a = ⟨y, w⟩ :=
      convStarTotal_eq_of_rel hR (Ne.symm hab) hrel.symm
    have h_l_eq : (⟨m₂, b⟩ : Quiver.Star x) = ⟨convLActMid hR a v, convLAct hR a v⟩ :=
      ((convLeftEquiv hR a).symm_apply_eq.mpr hv_eq.symm).symm
    have hr_tot : (Quiver.Total.mk m₂ y w : Quiver.Total V) =
        Quiver.Total.mk (convLActMid hR a v) y (convRAct hR a v) := by
      have hc := convStarTotal_congr_left hR h_l_eq a
      rwa [hw_eq, convStarTotal_convLAct_self hR a v] at hc
    exact (StructCat.sound_step (converseYBM hR) a v).trans
      (structCat_comp_congr hR h_l_eq.symm hr_tot.symm)

/-- Category equivalence `StructCat (converseYBM hR) ≌ Quotient R` (`thm:converse`), strictly
identifying objects and canonical generators. -/
@[expose] noncomputable def structCatEquivOfConverse :
    StructCat (converseYBM hR) ≌ CategoryTheory.Quotient R where
  functor := StructCat.lift (converseYBM hR)
    (Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor)
    (by intro _ _ _ a b; exact structCat_toQuotient_sound hR a b)
  inverse := CategoryTheory.Quotient.lift R (Paths.lift (StructCat.of (converseYBM hR)))
    (by intro _ _ p q h; exact quotient_toStructCat_sound hR p q h)
  unitIso := eqToIso (by
    have h1 : StructCat.of (converseYBM hR) ⋙q
        ((StructCat.lift (converseYBM hR)
          (Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor)
          (by intro _ _ _ a b; exact structCat_toQuotient_sound hR a b) ⋙
          CategoryTheory.Quotient.lift R (Paths.lift (StructCat.of (converseYBM hR)))
            (by intro _ _ p q h; exact quotient_toStructCat_sound hR p q h)).toPrefunctor) =
        StructCat.of (converseYBM hR) := by
      rw [← Functor.toPrefunctor_comp, ← Prefunctor.comp_assoc, StructCat.lift_spec,
        Prefunctor.comp_assoc, Functor.toPrefunctor_comp, CategoryTheory.Quotient.lift_spec,
        Paths.lift_spec]
    exact (StructCat.lift_unique (converseYBM hR) (StructCat.of (converseYBM hR))
      (StructCat.sound_step (converseYBM hR)) (𝟭 _) rfl).trans
      (StructCat.lift_unique (converseYBM hR) (StructCat.of (converseYBM hR))
        (StructCat.sound_step (converseYBM hR)) _ h1).symm)
  counitIso := eqToIso (by
    apply CategoryTheory.Quotient.lift_unique' R
    rw [← Functor.assoc, CategoryTheory.Quotient.lift_spec, Functor.comp_id]
    have hpref : Paths.of V ⋙q
        ((Paths.lift (StructCat.of (converseYBM hR)) ⋙
          StructCat.lift (converseYBM hR)
            (Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor)
            (by intro _ _ _ a b; exact structCat_toQuotient_sound hR a b)).toPrefunctor) =
        Paths.of V ⋙q (CategoryTheory.Quotient.functor R).toPrefunctor := by
      rw [← Functor.toPrefunctor_comp, ← Prefunctor.comp_assoc, Paths.lift_spec,
        StructCat.lift_spec]
    exact (Paths.lift_unique _ _ hpref).trans
      (Paths.lift_unique _ (CategoryTheory.Quotient.functor R) rfl).symm)
  functor_unitIso_comp X := by
    simp only [eqToIso.hom, eqToHom_app]
    rw [functor_map_eqToHom, eqToHom_trans, eqToHom_refl]

theorem structCatEquivOfConverse_functor_obj (x : V) :
    (structCatEquivOfConverse hR).functor.obj ((StructCat.of (converseYBM hR)).obj x) =
      (CategoryTheory.Quotient.functor R).obj ((Paths.of V).obj x) := rfl

theorem structCatEquivOfConverse_functor_map {x y : V} (a : x ⟶ y) :
    (structCatEquivOfConverse hR).functor.map ((StructCat.of (converseYBM hR)).map a) =
      (CategoryTheory.Quotient.functor R).map ((Paths.of V).map a) := rfl

theorem structCatEquivOfConverse_inverse_obj (x : V) :
    (structCatEquivOfConverse hR).inverse.obj
        ((CategoryTheory.Quotient.functor R).obj ((Paths.of V).obj x)) =
      (StructCat.of (converseYBM hR)).obj x := rfl

theorem structCatEquivOfConverse_inverse_map {x y : V} (a : x ⟶ y) :
    (structCatEquivOfConverse hR).inverse.map
        ((CategoryTheory.Quotient.functor R).map ((Paths.of V).map a)) =
      (StructCat.of (converseYBM hR)).map a :=
  Paths.lift_toPath (StructCat.of (converseYBM hR)) a

/-- Remark (`main.tex:1792`): `converseYBM hR` acts via `convBullet'` as
`(v •' w) | v ↦ (w •' v) | w` in `TensorHom Q Q`. -/
theorem converseYBM_apply_convBulletTotal {a b c : V} (v : a ⟶ c) (w : b ⟶ c) :
    converseYBM hR ⟨a, (convBulletTotal hR v w).2, v⟩ =
      ⟨b, Quiver.homOfEq (convBulletTotal hR w v).2 (convBulletTotal_source_eq hR v w).symm rfl,
        w⟩ := by
  let vw := (convBulletTotal hR v w).2
  have hd := convBulletTotal_source_eq hR v w
  let wv := Quiver.homOfEq (convBulletTotal hR w v).2 hd.symm rfl
  have h1 : convStarTotal hR vw wv = ⟨c, v⟩ := convBulletTotal_starTotal_self hR v w
  have h2 : convStarTotal hR (convBulletTotal hR w v).2
      (Quiver.homOfEq vw hd rfl) = ⟨c, w⟩ := convBulletTotal_starTotal_self hR w v
  have hl_eq : Quiver.Star.mk (convLAct hR vw v) = Quiver.Star.mk wv :=
    convStarTotal_inj hR vw ((convStarTotal_convLAct hR vw v).trans h1.symm)
  obtain ⟨hm, hl⟩ := Sigma.mk.inj hl_eq
  refine TensorHom.ext hm hl ?_
  have h_arg1 : (Quiver.Total.mk (convBulletTotal hR v w).1 (convLActMid hR vw v)
        (convLAct hR vw v) : Quiver.Total V) =
      Quiver.Total.mk (convBulletTotal hR w v).1 b (convBulletTotal hR w v).2 :=
    (total_eq_of_heq rfl hm hl).trans
      (total_mk_homOfEq_left (convBulletTotal hR w v).2 hd.symm)
  have h_arg2 : (Quiver.Total.mk (convBulletTotal hR v w).1 a vw : Quiver.Total V) =
      Quiver.Total.mk (convBulletTotal hR w v).1 a (Quiver.homOfEq vw hd rfl) :=
    (total_mk_homOfEq_left vw hd).symm
  have h_tot := convStarTotal_congr_total hR h_arg1 h_arg2
  rw [convStarTotal_convLAct_self hR vw v, h2] at h_tot
  exact (total_eq_star_and_costar _ _ h_tot).2.2

private lemma tensorHom_mid_fst_snd_heq {a c m₁ m₂ : V}
    {f₁ : a ⟶ m₁} {g₁ : m₁ ⟶ c} {f₂ : a ⟶ m₂} {g₂ : m₂ ⟶ c}
    (h : (⟨m₁, f₁, g₁⟩ : TensorHom Q Q a c) = ⟨m₂, f₂, g₂⟩) :
    m₁ = m₂ ∧ f₁ ≍ f₂ ∧ g₁ ≍ g₂ := by
  cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma rightActMap_comp_congr {a₁ a₂ b₁ b₂ c : V}
    {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ c} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ c}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : f₁ ≍ f₂) (hg : g₁ ≍ g₂)
    {s₁ : Quiver.Costar a₁} {s₂ : Quiver.Costar a₂}
    (hs : (Quiver.Total.mk s₁.1 a₁ s₁.2 : Quiver.Total V) = Quiver.Total.mk s₂.1 a₂ s₂.2) :
    rightActMap (converseYBM hR) g₁ (rightActMap (converseYBM hR) f₁ s₁) =
      rightActMap (converseYBM hR) g₂ (rightActMap (converseYBM hR) f₂ s₂) := by
  subst ha hb
  obtain rfl : f₁ = f₂ := eq_of_heq hf
  obtain rfl : g₁ = g₂ := eq_of_heq hg
  obtain rfl : s₁ = s₂ := costar_eq_of_total_eq hs; rfl

/-- Remark (`main.tex:1792`): `(V, convBullet' hR)` is a weak co-RC-system. -/
theorem convBullet'_isWeakCoRC : IsWeakCoRC (convBullet' hR) where
  symm _ _ _ _ _ := Iff.rfl
  source_eq _ _ _ _ _ _ _ h1 h2 := by
    simp only [convBullet'_apply, Option.some.injEq] at h1 h2
    rw [← h1, ← h2]; exact convBulletTotal_source_eq hR _ _
  co_rc_law a b c d x y z xy xz lhs hxy hxz hlhs := by
    simp only [convBullet'_apply, Option.some.injEq] at hxy hxz hlhs
    subst hxy hxz hlhs
    refine ⟨convBulletTotal hR y z, convBulletTotal hR y x,
      convBulletTotal hR (convBulletTotal hR y x).2 (convBulletTotal hR y z).2,
      rfl, rfl, rfl, ?_⟩
    let q := (convBulletTotal hR x y).2
    let p := (convBulletTotal hR q (convBulletTotal hR x z).2).2
    let d3 := (convBulletTotal hR q (convBulletTotal hR x z).2).1
    have hyb := ((isYangBaxterMap_iff_components (converseYBM hR)).mp
      (isYangBaxterMap_converseYBM hR) p q x).2.2
    have h_lhs : rightActMap (converseYBM hR) x (rightActMap (converseYBM hR) q ⟨d3, p⟩) =
        ⟨c, z⟩ := by
      rw [convRAct_convBulletTotal hR q (convBulletTotal hR x z).2,
        convRAct_convBulletTotal hR x z]
    have h_app := converseYBM_apply_convBulletTotal hR x y
    obtain ⟨hm, hl', hr⟩ :=
      tensorHom_mid_fst_snd_heq ((sigma_apply_mk (converseYBM hR) q x).symm.trans h_app)
    have hl : lAct (converseYBM hR) q x ≍ (convBulletTotal hR y x).2 :=
      hl'.trans (Quiver.homOfEq_heq _ _ _)
    have ha := convBulletTotal_source_eq hR x y
    let p' : d3 ⟶ (convBulletTotal hR y x).1 := Quiver.homOfEq p rfl ha
    have h_rhs := rightActMap_comp_congr hR ha hm hl hr (s₁ := ⟨d3, p⟩) (s₂ := ⟨d3, p'⟩)
      (total_mk_homOfEq_right p ha).symm
    have h_eq : rightActMap (converseYBM hR) y
        (rightActMap (converseYBM hR) (convBulletTotal hR y x).2 ⟨d3, p'⟩) = ⟨c, z⟩ :=
      h_rhs.symm.trans (hyb.symm.trans h_lhs)
    have h_step1 : rightActMap (converseYBM hR) (convBulletTotal hR y x).2 ⟨d3, p'⟩ =
        convBulletTotal hR y z :=
      (convBulletTotal_rAct hR _ y).symm.trans
        (congrArg (fun u : Quiver.Costar d ↦ convBulletTotal hR y u.2) h_eq)
    have h_step2 : (⟨d3, p'⟩ : Quiver.Costar (convBulletTotal hR y x).1) =
        convBulletTotal hR (convBulletTotal hR y x).2 (convBulletTotal hR y z).2 :=
      (convBulletTotal_rAct hR _ (convBulletTotal hR y x).2).symm.trans
        (congrArg (fun u : Quiver.Costar b ↦
          convBulletTotal hR (convBulletTotal hR y x).2 u.2) h_step1)
    have h_step3 := congrArg (fun u : Quiver.Costar (convBulletTotal hR y x).1 ↦
      (Quiver.Total.mk u.1 (convBulletTotal hR y x).1 u.2 : Quiver.Total V)) h_step2
    exact (total_mk_homOfEq_right p ha).symm.trans h_step3

/-- `(V, convBullet' hR)` is left-non-degenerate. -/
theorem convBullet'_isLeftNondegenerateWeakCoRC :
    IsLeftNondegenerateWeakCoRC (convBullet' hR) where
  bijective_leftAct _ _ a :=
    ⟨fun s ↦ convBulletTotal hR a s.2, convBulletTotal_bijective hR a, fun _ ↦ rfl⟩

end ConverseTheorem

end Papers.arxiv_2503_10327
