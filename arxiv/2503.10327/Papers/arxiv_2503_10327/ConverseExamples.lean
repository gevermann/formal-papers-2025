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

public import Papers.arxiv_2503_10327.Converse

/-!
# Examples of Braided Quivers from Converse Presentations

Formalization of Section 6.2 of Davide Ferri and Youichi Shibukawa,
*Structure groupoids of quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`):
automatic verification of condition `v` for quivers of out-degree at most `2`, finite
Schurian presentation machinery, and the three concrete examples (`ex:pres_0` on `8` vertices,
`ex:pres_1` on `3` vertices, and `ex:pres_2` on `4` vertices) producing involutive
non-degenerate quiver-theoretic Yang--Baxter maps with structure categories equivalent to the
presented quotient categories under standard Lean axioms. All declarations live in
`namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Out-degree at most `2`**: `isConverse_cond_v_of_outDegree_le_two`,
  `outDegree_le_two_of_fintype_card_le_two`, `isConverse_cond_v_of_fintype_card_le_two`.
* **Finite Schurian presentations**: `SchurianAdj`, `instQuiverSchurianAdj`,
  `instSubsingletonSchurianHom`, `instIsSchurianSchurianAdj`, `SchurianRel`, `schurianRel_mk_iff`.
* **Example `ex:pres_0` (`8` vertices, `24` arrows, `24` relations)**: `adj0`, `rel0`,
  `ex0_nontrivial`, `ex0_card_arrows`, `ex0_card_rels`, `ex0_isConversePresentation`, `ex0_ybm`,
  `ex0_isYangBaxterMap`, `ex0_isInvolutive`, `ex0_isNondegenerate`, `ex0_structCatEquiv`.
* **Example `ex:pres_1` (`3` vertices, `6` arrows, `3` relations)**: `adj1`, `rel1`,
  `ex1_nontrivial`, `ex1_card_arrows_and_rels`, `ex1_outDegree_le_two`,
  `ex1_isConversePresentation`, `ex1_ybm`, `ex1_isYangBaxterMap`, `ex1_isInvolutive`,
  `ex1_isNondegenerate`, `ex1_structCatEquiv`.
* **Example `ex:pres_2` (`4` vertices, `8` arrows, `4` relations)**: `adj2`, `rel2`,
  `ex2_nontrivial`, `ex2_card_arrows_and_rels`, `ex2_outDegree_le_two`,
  `ex2_isConversePresentation`, `ex2_ybm`, `ex2_isYangBaxterMap`, `ex2_isInvolutive`,
  `ex2_isNondegenerate`, `ex2_structCatEquiv`.

## Source correspondence

* `main.tex`:
  - Out-degree `≤ 2` criterion: `isConverse_cond_v_of_outDegree_le_two`,
    `outDegree_le_two_of_fintype_card_le_two`, `isConverse_cond_v_of_fintype_card_le_two`.
  - Schurian quivers: `SchurianAdj`, `instIsSchurianSchurianAdj`, `SchurianRel`.
  - `\label{ex:pres_0}`, `\label{fig:ex.pres.0}`: `adj0`, `rel0`, `ex0_*`.
  - `\label{ex:pres_1}`, `\label{fig:ex.pres.1}`: `adj1`, `rel1`, `ex1_*`.
  - `\label{ex:pres_2}`, `\label{fig:ex.pres.2}`: `adj2`, `rel2`, `ex2_*`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_10327

open CategoryTheory Quiver

/-! ### 1. Out-degree at most `2` implies condition `v` -/

section OutDegreeLeTwo

/-- Any quiver in which every vertex has at most two outgoing arrows automatically satisfies
condition `v` of `IsConversePresentation`. -/
theorem isConverse_cond_v_of_outDegree_le_two {V : Type*} [Quiver V] (R : HomRel (Paths V))
    (hle : ∀ ⦃lam : V⦄ (a b c : Quiver.Star lam), a = b ∨ a = c ∨ b = c) :
    ∀ ⦃lam : V⦄ (a b c : Quiver.Star lam), a ≠ b → a ≠ c → b ≠ c →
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
          (Quiver.Total.mk d₁ d₄ ab_ac : Quiver.Total V) = Quiver.Total.mk d₁ d₅ ba_bc := by
  intro lam a b c hab hac hbc
  rcases hle a b c with rfl | rfl | rfl <;> contradiction

/-- If `Fintype.card (Quiver.Star lam) ≤ 2` for every vertex `lam`, then any three outgoing
arrows from `lam` contain a duplicate pair. -/
theorem outDegree_le_two_of_fintype_card_le_two {V : Type*} [Quiver V]
    [∀ lam : V, Fintype (Quiver.Star lam)]
    (hcard : ∀ lam : V, Fintype.card (Quiver.Star lam) ≤ 2) :
    ∀ ⦃lam : V⦄ (a b c : Quiver.Star lam), a = b ∨ a = c ∨ b = c := by
  intro lam a b c
  by_contra h
  have hab : a ≠ b := fun heq ↦ h (Or.inl heq)
  have hac : a ≠ c := fun heq ↦ h (Or.inr (Or.inl heq))
  have hbc : b ≠ c := fun heq ↦ h (Or.inr (Or.inr heq))
  let f : Fin 3 → Quiver.Star lam
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  have hf : Function.Injective f := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => exact absurd hij hab
    | 0, 2 => exact absurd hij hac
    | 1, 0 => exact absurd hij.symm hab
    | 1, 2 => exact absurd hij hbc
    | 2, 0 => exact absurd hij.symm hac
    | 2, 1 => exact absurd hij.symm hbc
  have h3 := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at h3
  exact absurd (h3.trans (hcard lam)) (by decide)

/-- If `Fintype.card (Quiver.Star lam) ≤ 2` for every vertex `lam`, then condition `v` of
`IsConversePresentation` holds automatically. -/
theorem isConverse_cond_v_of_fintype_card_le_two {V : Type*} [Quiver V]
    (R : HomRel (Paths V)) [∀ lam : V, Fintype (Quiver.Star lam)]
    (hcard : ∀ lam : V, Fintype.card (Quiver.Star lam) ≤ 2) :
    ∀ ⦃lam : V⦄ (a b c : Quiver.Star lam), a ≠ b → a ≠ c → b ≠ c →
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
          (Quiver.Total.mk d₁ d₄ ab_ac : Quiver.Total V) = Quiver.Total.mk d₁ d₅ ba_bc :=
  isConverse_cond_v_of_outDegree_le_two R (outDegree_le_two_of_fintype_card_le_two hcard)

end OutDegreeLeTwo

/-! ### 2. Finite Schurian quivers and presentation verification -/

section Schurian

/-- Vertex wrapper for a finite Schurian quiver on `Fin n` determined by a decidable adjacency
predicate `adj : Fin n → Fin n → Bool`. -/
@[ext] structure SchurianAdj (n : ℕ) (adj : Fin n → Fin n → Bool) where
  /-- Underlying vertex index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

/-- Quiver instance on `SchurianAdj n adj` with a unique arrow `a ⟶ b` whenever
`adj a.val b.val = true`. -/
@[expose, instance_reducible] def instQuiverSchurianAdj (n : ℕ) (adj : Fin n → Fin n → Bool) :
    Quiver (SchurianAdj n adj) where
  Hom a b := PLift (adj a.val b.val = true)

scoped[Papers.arxiv_2503_10327] attribute [instance] instQuiverSchurianAdj

/-- Every hom-type of `SchurianAdj n adj` is a subsingleton. -/
theorem instSubsingletonSchurianHom (n : ℕ) (adj : Fin n → Fin n → Bool)
    (a b : SchurianAdj n adj) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

scoped[Papers.arxiv_2503_10327] attribute [instance] instSubsingletonSchurianHom

/-- `SchurianAdj n adj` is Schurian (`Quiver.IsSchurian`). -/
theorem instIsSchurianSchurianAdj (n : ℕ) (adj : Fin n → Fin n → Bool) :
    Quiver.IsSchurian (SchurianAdj n adj) :=
  ⟨instSubsingletonSchurianHom n adj⟩

scoped[Papers.arxiv_2503_10327] attribute [instance] instIsSchurianSchurianAdj

/-- Quadratic path relations on `Paths (SchurianAdj n adj)` generated by
`rel x.val m₁.val m₂.val y.val = true`. -/
inductive SchurianRel {n : ℕ} (adj : Fin n → Fin n → Bool)
    (rel : Fin n → Fin n → Fin n → Fin n → Bool) :
    HomRel (Paths (SchurianAdj n adj))
  | mk {x m₁ m₂ y : SchurianAdj n adj}
      (a : x ⟶ m₁) (v : m₁ ⟶ y) (b : x ⟶ m₂) (w : m₂ ⟶ y)
      (hrel : rel x.val m₁.val m₂.val y.val = true) :
      SchurianRel adj rel
        ((Paths.of (SchurianAdj n adj)).map a ≫ (Paths.of (SchurianAdj n adj)).map v)
        ((Paths.of (SchurianAdj n adj)).map b ≫ (Paths.of (SchurianAdj n adj)).map w)

private lemma schurian_twoPath_eq_iff {n : ℕ} {adj : Fin n → Fin n → Bool}
    {x m₁ m₂ y : SchurianAdj n adj}
    (a₁ : x ⟶ m₁) (v₁ : m₁ ⟶ y) (a₂ : x ⟶ m₂) (v₂ : m₂ ⟶ y) :
    ((Paths.of (SchurianAdj n adj)).map a₁ ≫ (Paths.of (SchurianAdj n adj)).map v₁ :
        (Paths.of (SchurianAdj n adj)).obj x ⟶ (Paths.of (SchurianAdj n adj)).obj y) =
      (Paths.of (SchurianAdj n adj)).map a₂ ≫ (Paths.of (SchurianAdj n adj)).map v₂ ↔
      m₁ = m₂ := by
  constructor
  · intro h
    exact (Path.cons.inj (h : (Path.nil.cons a₁).cons v₁ = (Path.nil.cons a₂).cons v₂)).1
  · rintro rfl
    have ha : a₁ = a₂ := Subsingleton.elim _ _
    have hv : v₁ = v₂ := Subsingleton.elim _ _
    subst ha hv; rfl

/-- Characterization of `SchurianRel adj rel` on two-step paths. -/
theorem schurianRel_mk_iff {n : ℕ} {adj : Fin n → Fin n → Bool}
    {rel : Fin n → Fin n → Fin n → Fin n → Bool}
    {x m₁ m₂ y : SchurianAdj n adj}
    (a : x ⟶ m₁) (v : m₁ ⟶ y) (b : x ⟶ m₂) (w : m₂ ⟶ y) :
    SchurianRel adj rel
        ((Paths.of (SchurianAdj n adj)).map a ≫ (Paths.of (SchurianAdj n adj)).map v)
        ((Paths.of (SchurianAdj n adj)).map b ≫ (Paths.of (SchurianAdj n adj)).map w) ↔
      rel x.val m₁.val m₂.val y.val = true := by
  constructor
  · intro hr
    have hcases : ∀ ⦃p q : (Paths.of (SchurianAdj n adj)).obj x ⟶
          (Paths.of (SchurianAdj n adj)).obj y⦄,
        SchurianRel adj rel p q →
        ∃ (m₁' m₂' : SchurianAdj n adj) (a' : x ⟶ m₁') (v' : m₁' ⟶ y)
          (b' : x ⟶ m₂') (w' : m₂' ⟶ y),
          p = (Paths.of (SchurianAdj n adj)).map a' ≫ (Paths.of (SchurianAdj n adj)).map v' ∧
          q = (Paths.of (SchurianAdj n adj)).map b' ≫ (Paths.of (SchurianAdj n adj)).map w' ∧
          rel x.val m₁'.val m₂'.val y.val = true := by
      intro p q h
      cases h with
      | mk a' v' b' w' hrel => exact ⟨_, _, a', v', b', w', rfl, rfl, hrel⟩
    obtain ⟨m₁', m₂', a', v', b', w', hp, hq, hrel⟩ := hcases hr
    have hm₁ : m₁' = m₁ := (schurian_twoPath_eq_iff a' v' a v).mp hp.symm
    have hm₂ : m₂' = m₂ := (schurian_twoPath_eq_iff b' w' b w).mp hq.symm
    subst hm₁ hm₂; exact hrel
  · exact SchurianRel.mk a v b w

private def symRelBool {n : ℕ} (rel : Fin n → Fin n → Fin n → Fin n → Bool)
    (x m₁ m₂ y : Fin n) : Bool :=
  rel x m₁ m₂ y || rel x m₂ m₁ y

private def pairOutBool {n : ℕ} (adj : Fin n → Fin n → Bool) (outs : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool) (x b₁ b₂ : Fin n) : Fin n :=
  ((outs b₁).find? fun d ↦ adj b₂ d && symRelBool rel x b₁ b₂ d).getD b₁

private def pairInBool {n : ℕ} (adj : Fin n → Fin n → Bool) (ins : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool) (y a₁ a₂ : Fin n) : Fin n :=
  ((ins a₁).find? fun d ↦ adj d a₂ && symRelBool rel d a₁ a₂ y).getD a₁

private def zOutBool {n : ℕ} (adj : Fin n → Fin n → Bool) (outs : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool) (x y : Fin n) : Fin n :=
  ((outs y).find? fun z ↦
    (outs x).all fun b ↦ !(adj b z && symRelBool rel x y b z) || b == y).getD y

private def zInBool {n : ℕ} (adj : Fin n → Fin n → Bool) (ins : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool) (x y : Fin n) : Fin n :=
  ((ins x).find? fun z ↦
    (ins y).all fun b ↦ !(adj z b && symRelBool rel z x b y) || b == x).getD x

private def checkPresBase {n : ℕ} (adj : Fin n → Fin n → Bool)
    (outs ins : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool) : Bool :=
  let xs := List.finRange n
  let sym := symRelBool rel
  let okOuts := xs.all fun a ↦ xs.all fun b ↦ ((outs a).contains b) == adj a b
  let okIns := xs.all fun a ↦ xs.all fun b ↦ ((ins b).contains a) == adj a b
  let okUnique := xs.all fun x ↦ (outs x).all fun m₀ ↦ (outs m₀).all fun y ↦
    (outs x).all fun m₁ ↦ (outs x).all fun m₂ ↦
      !(m₁ != m₂ && adj m₁ y && adj m₂ y && sym x m₀ m₁ y && sym x m₀ m₂ y)
  let okII := xs.all fun x ↦ (outs x).all fun b₁ ↦ (outs x).all fun b₂ ↦
    b₁ == b₂ ||
      (let d := pairOutBool adj outs rel x b₁ b₂
       adj b₁ d && adj b₂ d && sym x b₁ b₂ d &&
       (outs b₁).all fun d' ↦ !(adj b₂ d' && sym x b₁ b₂ d') || (d' == d))
  let okIIOp := xs.all fun y ↦ (ins y).all fun a₁ ↦ (ins y).all fun a₂ ↦
    a₁ == a₂ ||
      (let d := pairInBool adj ins rel y a₁ a₂
       adj d a₁ && adj d a₂ && sym d a₁ a₂ y &&
       (ins a₁).all fun d' ↦ !(adj d' a₂ && sym d' a₁ a₂ y) || (d' == d))
  let okIII := xs.all fun x ↦ (outs x).all fun y ↦
    let z := zOutBool adj outs rel x y
    adj y z &&
    ((outs y).all fun v ↦ v == z ||
      (outs x).any fun b ↦ b != y && adj b v && sym x y b v) &&
    ((outs x).all fun b ↦ !(adj b z && sym x y b z) || b == y)
  let okIIIOp := xs.all fun x ↦ (outs x).all fun y ↦
    let z' := zInBool adj ins rel x y
    adj z' x &&
    ((ins x).all fun v ↦ v == z' ||
      (ins y).any fun b ↦ b != x && adj v b && sym v x b y) &&
    ((ins y).all fun b ↦ !(adj z' b && sym z' x b y) || b == x)
  okOuts && okIns && okUnique && okII && okIIOp && okIII && okIIIOp

private def checkPresV {n : ℕ} (adj : Fin n → Fin n → Bool) (outs : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun x ↦ (outs x).all fun a ↦ (outs x).all fun b ↦
    (outs x).all fun c ↦
      (a == b || a == c || b == c) ||
        (let d₁ := pairOutBool adj outs rel x a b
         let d₂ := pairOutBool adj outs rel x a c
         let d₃ := pairOutBool adj outs rel x b c
         let d₄ := pairOutBool adj outs rel a d₁ d₂
         adj d₁ d₄ && adj d₃ d₄ && symRelBool rel b d₁ d₃ d₄)

private lemma symRel_schurianRel_of_bool {n : ℕ} {adj : Fin n → Fin n → Bool}
    {rel : Fin n → Fin n → Fin n → Fin n → Bool}
    {x m₁ m₂ y : SchurianAdj n adj}
    (a : x ⟶ m₁) (v : m₁ ⟶ y) (b : x ⟶ m₂) (w : m₂ ⟶ y)
    (h : symRelBool rel x.val m₁.val m₂.val y.val = true) :
    SymRel (SchurianRel adj rel)
      ((Paths.of (SchurianAdj n adj)).map a ≫ (Paths.of (SchurianAdj n adj)).map v)
      ((Paths.of (SchurianAdj n adj)).map b ≫ (Paths.of (SchurianAdj n adj)).map w) := by
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact Or.inl (SchurianRel.mk a v b w h1)
  · exact Or.inr (SchurianRel.mk b w a v h2)

private lemma symRel_schurian_cases {n : ℕ} {adj : Fin n → Fin n → Bool}
    {rel : Fin n → Fin n → Fin n → Fin n → Bool} {x y : SchurianAdj n adj}
    {p q : (Paths.of (SchurianAdj n adj)).obj x ⟶ (Paths.of (SchurianAdj n adj)).obj y}
    (h : SymRel (SchurianRel adj rel) p q) :
    ∃ (m₀ m₁ : SchurianAdj n adj) (a : x ⟶ m₀) (v : m₀ ⟶ y) (b : x ⟶ m₁) (w : m₁ ⟶ y),
      p = (Paths.of (SchurianAdj n adj)).map a ≫ (Paths.of (SchurianAdj n adj)).map v ∧
      q = (Paths.of (SchurianAdj n adj)).map b ≫ (Paths.of (SchurianAdj n adj)).map w ∧
      symRelBool rel x.val m₀.val m₁.val y.val = true := by
  rcases h with h1 | h2
  · cases h1 with
    | mk a v b w hr =>
      exact ⟨_, _, a, v, b, w, rfl, rfl, Bool.or_eq_true_iff.mpr (Or.inl hr)⟩
  · cases h2 with
    | mk b w a v hr =>
      exact ⟨_, _, a, v, b, w, rfl, rfl, Bool.or_eq_true_iff.mpr (Or.inr hr)⟩

private lemma symRel_schurianRel_extract {n : ℕ} {adj : Fin n → Fin n → Bool}
    {rel : Fin n → Fin n → Fin n → Fin n → Bool}
    {x m₁ m₂ y : SchurianAdj n adj}
    {a : x ⟶ m₁} {v : m₁ ⟶ y} {b : x ⟶ m₂} {w : m₂ ⟶ y}
    (h : SymRel (SchurianRel adj rel)
      ((Paths.of (SchurianAdj n adj)).map a ≫ (Paths.of (SchurianAdj n adj)).map v)
      ((Paths.of (SchurianAdj n adj)).map b ≫ (Paths.of (SchurianAdj n adj)).map w)) :
    symRelBool rel x.val m₁.val m₂.val y.val = true := by
  obtain ⟨m₀, m₁', a', v', b', w', hp, hq, hsym⟩ := symRel_schurian_cases h
  have hm₀ : m₀ = m₁ := (schurian_twoPath_eq_iff a' v' a v).mp hp.symm
  have hm₁ : m₁' = m₂ := (schurian_twoPath_eq_iff b' w' b w).mp hq.symm
  subst hm₀ hm₁; exact hsym

private lemma star_eq_of_val_eq {n : ℕ} {adj : Fin n → Fin n → Bool} {lam : SchurianAdj n adj}
    {a b : Quiver.Star lam} (h : a.1.val = b.1.val) : a = b := by
  obtain ⟨⟨va⟩, ha⟩ := a; obtain ⟨⟨vb⟩, hb⟩ := b; cases h
  exact congrArg (fun x ↦ (⟨⟨va⟩, x⟩ : Quiver.Star lam)) (Subsingleton.elim ha hb)

private lemma costar_eq_of_val_eq {n : ℕ} {adj : Fin n → Fin n → Bool} {mu : SchurianAdj n adj}
    {a b : Quiver.Costar mu} (h : a.1.val = b.1.val) : a = b := by
  obtain ⟨⟨va⟩, ha⟩ := a; obtain ⟨⟨vb⟩, hb⟩ := b; cases h
  exact congrArg (fun x ↦ (⟨⟨va⟩, x⟩ : Quiver.Costar mu)) (Subsingleton.elim ha hb)

private lemma cond_iii_unique_of_iiia_iiib {V : Type*} [Quiver V] (R : HomRel (Paths V))
    {x y : V} (a : x ⟶ y) {z₁ z₂ : Quiver.Star y}
    (h1a : ∀ v : Quiver.Star y, v ≠ z₁ → ∃ (b : Quiver.Star x) (w : b.1 ⟶ v.1),
      b ≠ ⟨y, a⟩ ∧ SymRel R ((Paths.of V).map a ≫ (Paths.of V).map v.2)
        ((Paths.of V).map b.2 ≫ (Paths.of V).map w))
    (h2b : ∀ (b : Quiver.Star x) (w : b.1 ⟶ z₂.1),
      SymRel R ((Paths.of V).map a ≫ (Paths.of V).map z₂.2)
        ((Paths.of V).map b.2 ≫ (Paths.of V).map w) →
      b = ⟨y, a⟩ ∧ w ≍ z₂.2) :
    z₂ = z₁ := by
  by_contra hne
  obtain ⟨b, w, hba, hrel⟩ := h1a z₂ hne
  exact hba (h2b b w hrel).1

private lemma cond_iii_op_unique_of_iiia_iiib {V : Type*} [Quiver V] (R : HomRel (Paths V))
    {x y : V} (a : x ⟶ y) {z₁ z₂ : Quiver.Costar x}
    (h1a : ∀ v : Quiver.Costar x, v ≠ z₁ → ∃ (b : Quiver.Costar y) (w : v.1 ⟶ b.1),
      b ≠ ⟨x, a⟩ ∧ SymRel R ((Paths.of V).map v.2 ≫ (Paths.of V).map a)
        ((Paths.of V).map w ≫ (Paths.of V).map b.2))
    (h2b : ∀ (b : Quiver.Costar y) (w : z₂.1 ⟶ b.1),
      SymRel R ((Paths.of V).map z₂.2 ≫ (Paths.of V).map a)
        ((Paths.of V).map w ≫ (Paths.of V).map b.2) →
      b = ⟨x, a⟩ ∧ w ≍ z₂.2) :
    z₂ = z₁ := by
  by_contra hne
  obtain ⟨b, w, hba, hrel⟩ := h1a z₂ hne
  exact hba (h2b b w hrel).1

private lemma schurian_cond_i_unique {n : ℕ}
    (adj : Fin n → Fin n → Bool) (outs : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool)
    (mem_outs : ∀ {a b : Fin n}, adj a b = true → b ∈ outs a)
    (hokUnique : ∀ x : Fin n, ∀ m₀ ∈ outs x, ∀ y ∈ outs m₀, ∀ m₁ ∈ outs x, ∀ m₂ ∈ outs x,
      (!(m₁ != m₂ && adj m₁ y && adj m₂ y && symRelBool rel x m₀ m₁ y &&
        symRelBool rel x m₀ m₂ y)) = true)
    ⦃X Y : Paths (SchurianAdj n adj)⦄ (p q₁ q₂ : X ⟶ Y)
    (h₁ : SymRel (SchurianRel adj rel) p q₁) (h₂ : SymRel (SchurianRel adj rel) p q₂) :
    q₁ = q₂ := by
  let x : SchurianAdj n adj := X
  let y : SchurianAdj n adj := Y
  have h₁' : SymRel (SchurianRel adj rel)
      (p : (Paths.of (SchurianAdj n adj)).obj x ⟶ (Paths.of (SchurianAdj n adj)).obj y) q₁ :=
    h₁
  have h₂' : SymRel (SchurianRel adj rel)
      (p : (Paths.of (SchurianAdj n adj)).obj x ⟶ (Paths.of (SchurianAdj n adj)).obj y) q₂ :=
    h₂
  obtain ⟨m₀, m₁, a, v, b₁, w₁, hp₁, hq₁, hs₁⟩ := symRel_schurian_cases h₁'
  obtain ⟨m₀', m₂, a', v', b₂, w₂, hp₂, hq₂, hs₂⟩ := symRel_schurian_cases h₂'
  subst hp₁ hq₁ hq₂
  have hm0 : m₀ = m₀' := (schurian_twoPath_eq_iff a v a' v').mp hp₂
  subst hm0
  have hm12 : m₁.val = m₂.val := by
    by_contra hne
    have hbad := hokUnique x.val m₀.val (mem_outs a.down) y.val (mem_outs v.down)
      m₁.val (mem_outs b₁.down) m₂.val (mem_outs b₂.down)
    rw [bne_iff_ne.mpr hne, w₁.down, w₂.down, hs₁, hs₂] at hbad
    simp at hbad
  have hm : m₁ = m₂ := SchurianAdj.ext hm12; subst hm
  exact (schurian_twoPath_eq_iff b₁ w₁ b₂ w₂).mpr rfl

private theorem isConversePresentation_of_checkPres {n : ℕ}
    (adj : Fin n → Fin n → Bool) (outs ins : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool)
    (hbase : checkPresBase adj outs ins rel = true)
    (hv : ∀ ⦃lam : SchurianAdj n adj⦄ (a b c : Quiver.Star lam), a ≠ b → a ≠ c → b ≠ c →
      ∀ {d₁ d₂ d₃ d₄ : SchurianAdj n adj} {ab : a.1 ⟶ d₁} {ba : b.1 ⟶ d₁}
        {ac : a.1 ⟶ d₂} {ca : c.1 ⟶ d₂}
        {bc : b.1 ⟶ d₃} {cb : c.1 ⟶ d₃}
        {ab_ac : d₁ ⟶ d₄} {ac_ab : d₂ ⟶ d₄},
        SymRel (SchurianRel adj rel) ((Paths.of _).map a.2 ≫ (Paths.of _).map ab)
          ((Paths.of _).map b.2 ≫ (Paths.of _).map ba) →
        SymRel (SchurianRel adj rel) ((Paths.of _).map a.2 ≫ (Paths.of _).map ac)
          ((Paths.of _).map c.2 ≫ (Paths.of _).map ca) →
        SymRel (SchurianRel adj rel) ((Paths.of _).map b.2 ≫ (Paths.of _).map bc)
          ((Paths.of _).map c.2 ≫ (Paths.of _).map cb) →
        SymRel (SchurianRel adj rel) ((Paths.of _).map ab ≫ (Paths.of _).map ab_ac)
          ((Paths.of _).map ac ≫ (Paths.of _).map ac_ab) →
        ∃ (d₅ : SchurianAdj n adj) (ba_bc : d₁ ⟶ d₅) (bc_ba : d₃ ⟶ d₅),
          SymRel (SchurianRel adj rel) ((Paths.of _).map ba ≫ (Paths.of _).map ba_bc)
            ((Paths.of _).map bc ≫ (Paths.of _).map bc_ba) ∧
          (Quiver.Total.mk d₁ d₄ ab_ac : Quiver.Total (SchurianAdj n adj)) =
            Quiver.Total.mk d₁ d₅ ba_bc) :
    IsConversePresentation (SchurianRel adj rel) := by
  dsimp [checkPresBase] at hbase
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hbase
  rcases hbase with
    ⟨⟨⟨⟨⟨⟨hokOuts, hokIns⟩, hokUnique⟩, hokII⟩, hokIIOp⟩, hokIII⟩, hokIIIOp⟩
  have mem_outs : ∀ {a b : Fin n}, adj a b = true → b ∈ outs a := by
    intro a b hab; have h := hokOuts a b; rw [hab, beq_true] at h
    exact List.contains_iff_mem.mp h
  have outs_adj : ∀ {a b : Fin n}, b ∈ outs a → adj a b = true := by
    intro a b hb; have h := hokOuts a b; rw [List.contains_iff_mem.mpr hb] at h
    exact (beq_iff_eq.mp h).symm
  have mem_ins : ∀ {a b : Fin n}, adj a b = true → a ∈ ins b := by
    intro a b hab; have h := hokIns a b; rw [hab, beq_true] at h
    exact List.contains_iff_mem.mp h
  have ins_adj : ∀ {a b : Fin n}, a ∈ ins b → adj a b = true := by
    intro a b ha; have h := hokIns a b; rw [List.contains_iff_mem.mpr ha] at h
    exact (beq_iff_eq.mp h).symm
  refine ⟨?_, schurian_cond_i_unique adj outs rel mem_outs hokUnique, ?_, ?_, ?_, ?_, hv⟩
  · intro x y p q hr; cases hr with | mk a v b w _ => exact ⟨_, _, a, v, b, w, rfl, rfl⟩
  · intro lam a b hab
    have hne : a.1.val ≠ b.1.val := fun h ↦ hab (star_eq_of_val_eq h)
    have hA : a.1.val ∈ outs lam.val := mem_outs a.2.down
    have hB : b.1.val ∈ outs lam.val := mem_outs b.2.down
    have hii := hokII lam.val a.1.val hA b.1.val hB
    rw [beq_false_of_ne hne, Bool.false_or] at hii
    simp only [Bool.and_eq_true, List.all_eq_true] at hii
    rcases hii with ⟨⟨⟨hd1, hd2⟩, hsym⟩, huniq⟩
    let d := pairOutBool adj outs rel lam.val a.1.val b.1.val
    refine ⟨⟨⟨d⟩, ⟨hd1⟩, ⟨hd2⟩⟩, symRel_schurianRel_of_bool a.2 ⟨hd1⟩ b.2 ⟨hd2⟩ hsym, ?_⟩
    rintro ⟨d', v', w'⟩ hrel'
    have hsym' := symRel_schurianRel_extract hrel'
    have hu := huniq d'.val (mem_outs v'.down)
    rw [w'.down, hsym'] at hu
    simp only [Bool.true_and, Bool.not_true, Bool.false_or, beq_iff_eq] at hu
    have hd_eq : d' = ⟨d⟩ := SchurianAdj.ext hu
    subst hd_eq
    have hv' : v' = ⟨hd1⟩ := Subsingleton.elim _ _
    have hw' : w' = ⟨hd2⟩ := Subsingleton.elim _ _
    subst hv' hw'; rfl
  · intro mu a b hab
    have hne : a.1.val ≠ b.1.val := fun h ↦ hab (costar_eq_of_val_eq h)
    have hA : a.1.val ∈ ins mu.val := mem_ins a.2.down
    have hB : b.1.val ∈ ins mu.val := mem_ins b.2.down
    have hii := hokIIOp mu.val a.1.val hA b.1.val hB
    rw [beq_false_of_ne hne, Bool.false_or] at hii
    simp only [Bool.and_eq_true, List.all_eq_true] at hii
    rcases hii with ⟨⟨⟨hd1, hd2⟩, hsym⟩, huniq⟩
    let d := pairInBool adj ins rel mu.val a.1.val b.1.val
    refine ⟨⟨⟨d⟩, ⟨hd1⟩, ⟨hd2⟩⟩, symRel_schurianRel_of_bool ⟨hd1⟩ a.2 ⟨hd2⟩ b.2 hsym, ?_⟩
    rintro ⟨d', v', w'⟩ hrel'
    have hsym' := symRel_schurianRel_extract hrel'
    have hu := huniq d'.val (mem_ins v'.down)
    rw [w'.down, hsym'] at hu
    simp only [Bool.true_and, Bool.not_true, Bool.false_or, beq_iff_eq] at hu
    have hd_eq : d' = ⟨d⟩ := SchurianAdj.ext hu
    subst hd_eq
    have hv' : v' = ⟨hd1⟩ := Subsingleton.elim _ _
    have hw' : w' = ⟨hd2⟩ := Subsingleton.elim _ _
    subst hv' hw'; rfl
  · intro x y a
    have h3 := hokIII x.val y.val (mem_outs a.down)
    rcases h3 with ⟨⟨hz, hiiia⟩, hiiib⟩
    let zVal := zOutBool adj outs rel x.val y.val
    let z : Quiver.Star y := ⟨⟨zVal⟩, ⟨hz⟩⟩
    have hz_a : ∀ v : Quiver.Star y, v ≠ z → ∃ (b : Quiver.Star x) (w : b.1 ⟶ v.1),
        b ≠ ⟨y, a⟩ ∧ SymRel (SchurianRel adj rel)
          ((Paths.of (SchurianAdj n adj)).map a ≫ (Paths.of (SchurianAdj n adj)).map v.2)
          ((Paths.of (SchurianAdj n adj)).map b.2 ≫ (Paths.of (SchurianAdj n adj)).map w) := by
      intro v hv
      have hv_ne : v.1.val ≠ zVal := fun h ↦ hv (star_eq_of_val_eq h)
      have hv_chk := hiiia v.1.val (mem_outs v.2.down)
      rw [beq_false_of_ne hv_ne, Bool.false_or, List.any_eq_true] at hv_chk
      rcases hv_chk with ⟨bVal, hb_mem, hb_cond⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb_cond
      rcases hb_cond with ⟨⟨hb_ne, hbv⟩, hsym⟩
      exact ⟨⟨⟨bVal⟩, ⟨outs_adj hb_mem⟩⟩, ⟨hbv⟩,
        fun h ↦ hb_ne (congrArg (fun s : Quiver.Star x ↦ s.1.val) h),
        symRel_schurianRel_of_bool a v.2 ⟨outs_adj hb_mem⟩ ⟨hbv⟩ hsym⟩
    have hz_b : ∀ (b : Quiver.Star x) (w : b.1 ⟶ z.1),
        SymRel (SchurianRel adj rel)
          ((Paths.of (SchurianAdj n adj)).map a ≫ (Paths.of (SchurianAdj n adj)).map z.2)
          ((Paths.of (SchurianAdj n adj)).map b.2 ≫ (Paths.of (SchurianAdj n adj)).map w) →
        b = ⟨y, a⟩ ∧ w ≍ z.2 := by
      intro b w hrel
      have hsym := symRel_schurianRel_extract hrel
      have hu := hiiib b.1.val (mem_outs b.2.down)
      rw [w.down, hsym] at hu
      simp only [Bool.true_and, Bool.not_true, Bool.false_or, beq_iff_eq] at hu
      have hb : b = ⟨y, a⟩ := star_eq_of_val_eq hu
      refine ⟨hb, ?_⟩
      have hby : b.1 = y := congrArg Sigma.fst hb
      cases hby; exact heq_of_eq (Subsingleton.elim _ _)
    exact ⟨z, ⟨hz_a, hz_b⟩, fun z' ⟨_, hz'b⟩ ↦ cond_iii_unique_of_iiia_iiib _ a hz_a hz'b⟩
  · intro x y a
    have h3 := hokIIIOp x.val y.val (mem_outs a.down)
    rcases h3 with ⟨⟨hz', hiiia⟩, hiiib⟩
    let zVal := zInBool adj ins rel x.val y.val
    let z' : Quiver.Costar x := ⟨⟨zVal⟩, ⟨hz'⟩⟩
    have hz'_a : ∀ v : Quiver.Costar x, v ≠ z' → ∃ (b : Quiver.Costar y) (w : v.1 ⟶ b.1),
        b ≠ ⟨x, a⟩ ∧ SymRel (SchurianRel adj rel)
          ((Paths.of (SchurianAdj n adj)).map v.2 ≫ (Paths.of (SchurianAdj n adj)).map a)
          ((Paths.of (SchurianAdj n adj)).map w ≫ (Paths.of (SchurianAdj n adj)).map b.2) := by
      intro v hv
      have hv_ne : v.1.val ≠ zVal := fun h ↦ hv (costar_eq_of_val_eq h)
      have hv_chk := hiiia v.1.val (mem_ins v.2.down)
      rw [beq_false_of_ne hv_ne, Bool.false_or, List.any_eq_true] at hv_chk
      rcases hv_chk with ⟨bVal, hb_mem, hb_cond⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb_cond
      rcases hb_cond with ⟨⟨hb_ne, hvb⟩, hsym⟩
      exact ⟨⟨⟨bVal⟩, ⟨ins_adj hb_mem⟩⟩, ⟨hvb⟩,
        fun h ↦ hb_ne (congrArg (fun s : Quiver.Costar y ↦ s.1.val) h),
        symRel_schurianRel_of_bool v.2 a ⟨hvb⟩ ⟨ins_adj hb_mem⟩ hsym⟩
    have hz'_b : ∀ (b : Quiver.Costar y) (w : z'.1 ⟶ b.1),
        SymRel (SchurianRel adj rel)
          ((Paths.of (SchurianAdj n adj)).map z'.2 ≫ (Paths.of (SchurianAdj n adj)).map a)
          ((Paths.of (SchurianAdj n adj)).map w ≫ (Paths.of (SchurianAdj n adj)).map b.2) →
        b = ⟨x, a⟩ ∧ w ≍ z'.2 := by
      intro b w hrel
      have hsym := symRel_schurianRel_extract hrel
      have hu := hiiib b.1.val (mem_ins b.2.down)
      rw [w.down, hsym] at hu
      simp only [Bool.true_and, Bool.not_true, Bool.false_or, beq_iff_eq] at hu
      have hb : b = ⟨x, a⟩ := costar_eq_of_val_eq hu
      refine ⟨hb, ?_⟩
      have hbx : b.1 = x := congrArg Sigma.fst hb
      cases hbx; exact heq_of_eq (Subsingleton.elim _ _)
    exact ⟨z', ⟨hz'_a, hz'_b⟩,
      fun z'' ⟨_, hz''b⟩ ↦ cond_iii_op_unique_of_iiia_iiib _ a hz'_a hz''b⟩

private theorem isConversePresentation_of_checkPresV {n : ℕ}
    (adj : Fin n → Fin n → Bool) (outs ins : Fin n → List (Fin n))
    (rel : Fin n → Fin n → Fin n → Fin n → Bool)
    (hbase : checkPresBase adj outs ins rel = true)
    (hvchk : checkPresV adj outs rel = true) :
    IsConversePresentation (SchurianRel adj rel) := by
  have hbase' := hbase
  dsimp [checkPresBase] at hbase'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hbase'
  rcases hbase' with ⟨⟨⟨⟨⟨⟨hokOuts, _⟩, hokUnique⟩, hokII⟩, _⟩, _⟩, _⟩
  have mem_outs : ∀ {a b : Fin n}, adj a b = true → b ∈ outs a := by
    intro a b hab; have h := hokOuts a b; rw [hab, beq_true] at h
    exact List.contains_iff_mem.mp h
  have huniq := schurian_cond_i_unique adj outs rel mem_outs hokUnique
  dsimp [checkPresV] at hvchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hvchk
  refine isConversePresentation_of_checkPres adj outs ins rel hbase ?_
  intro lam a b c hab hac hbc d₁ d₂ d₃ d₄ ab ba ac ca bc cb ab_ac ac_ab h1 h2 h3 h4
  have hab_v : a.1.val ≠ b.1.val := fun h ↦ hab (star_eq_of_val_eq h)
  have hac_v : a.1.val ≠ c.1.val := fun h ↦ hac (star_eq_of_val_eq h)
  have hbc_v : b.1.val ≠ c.1.val := fun h ↦ hbc (star_eq_of_val_eq h)
  have hd12 : d₁.val ≠ d₂.val := by
    intro hd
    have hdeq : d₁ = d₂ := SchurianAdj.ext hd
    subst hdeq
    have heq_ab_ac : ab = ac := Subsingleton.elim _ _
    subst heq_ab_ac
    have hq := huniq _ _ _ h1 h2
    exact hbc (star_eq_of_val_eq (congrArg (fun x : SchurianAdj n adj ↦ x.val)
      ((schurian_twoPath_eq_iff b.2 ba c.2 ca).mp hq)))
  have hpair : ∀ {x' : SchurianAdj n adj} {u v : Quiver.Star x'} {d' : SchurianAdj n adj}
      {ud : u.1 ⟶ d'} {vd : v.1 ⟶ d'}, u.1.val ≠ v.1.val →
      SymRel (SchurianRel adj rel) ((Paths.of _).map u.2 ≫ (Paths.of _).map ud)
        ((Paths.of _).map v.2 ≫ (Paths.of _).map vd) →
      d'.val = pairOutBool adj outs rel x'.val u.1.val v.1.val := by
    intro x' u v d' ud vd huv hrel
    have hii := hokII x'.val u.1.val (mem_outs u.2.down) v.1.val (mem_outs v.2.down)
    rw [beq_false_of_ne huv, Bool.false_or] at hii
    simp only [Bool.and_eq_true, List.all_eq_true] at hii
    have hu := hii.2 d'.val (mem_outs ud.down)
    rw [vd.down, symRel_schurianRel_extract hrel] at hu
    simp only [Bool.true_and, Bool.not_true, Bool.false_or, beq_iff_eq] at hu
    exact hu
  have e1 := hpair hab_v h1
  have e2 := hpair hac_v h2
  have e3 := hpair hbc_v h3
  have e4 := hpair (u := ⟨d₁, ab⟩) (v := ⟨d₂, ac⟩) hd12 h4
  have hA : a.1.val ∈ outs lam.val := mem_outs a.2.down
  have hB : b.1.val ∈ outs lam.val := mem_outs b.2.down
  have hC : c.1.val ∈ outs lam.val := mem_outs c.2.down
  have hchk := hvchk lam.val a.1.val hA b.1.val hB c.1.val hC
  rw [beq_false_of_ne hab_v, beq_false_of_ne hac_v, beq_false_of_ne hbc_v,
    Bool.false_or, Bool.false_or, Bool.false_or] at hchk
  rw [← e1, ← e2, ← e3, ← e4] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨_, hd34⟩, hsym⟩
  exact ⟨d₄, ab_ac, ⟨hd34⟩, symRel_schurianRel_of_bool ba ab_ac bc ⟨hd34⟩ hsym, rfl⟩

end Schurian

/-! ### 3. Example `ex:pres_0` (`8` vertices, `24` arrows, `24` relations) -/

section Example0

/-- Adjacency matrix of the bidirectional `3`-cube quiver (`ex:pres_0`), with vertices `{1..8}`
represented as `0..7` in `Fin 8`. -/
@[expose] def adj0 (a b : Fin 8) : Bool :=
  match a.val, b.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 0 | 0, 3 => true
  | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 7 | 7, 6 | 7, 4 | 4, 7 => true
  | 0, 4 | 4, 0 | 3, 7 | 7, 3 | 1, 5 | 5, 1 | 2, 6 | 6, 2 => true
  | _, _ => false

private def nbrs0 (a : Fin 8) : List (Fin 8) :=
  match a.val with
  | 0 => [1, 3, 4] | 1 => [0, 2, 5] | 2 => [1, 3, 6] | 3 => [0, 2, 7]
  | 4 => [0, 5, 7] | 5 => [1, 4, 6] | 6 => [2, 5, 7] | 7 => [3, 4, 6]
  | _ => []

/-- Generating `24` quadratic relations of `ex:pres_0`. -/
@[expose] def rel0 (x m₁ m₂ y : Fin 8) : Bool :=
  match x.val, m₁.val, m₂.val, y.val with
  | 0, 1, 3, 2 | 0, 1, 4, 5 | 0, 3, 4, 7 => true
  | 1, 0, 5, 4 | 1, 0, 2, 3 | 1, 2, 5, 6 => true
  | 2, 1, 3, 0 | 2, 1, 6, 5 | 2, 3, 6, 7 => true
  | 3, 0, 2, 1 | 3, 0, 7, 4 | 3, 2, 7, 6 => true
  | 4, 0, 5, 1 | 4, 0, 7, 3 | 4, 5, 7, 6 => true
  | 5, 1, 4, 0 | 5, 1, 6, 2 | 5, 4, 6, 7 => true
  | 6, 2, 5, 1 | 6, 2, 7, 3 | 6, 5, 7, 4 => true
  | 7, 3, 4, 0 | 7, 3, 6, 2 | 7, 4, 6, 5 => true
  | _, _, _, _ => false

/-- `SchurianAdj 8 adj0` is nontrivial. -/
theorem ex0_nontrivial : Nontrivial (SchurianAdj 8 adj0) :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- `adj0` encodes `24` directed arrows. -/
theorem ex0_card_arrows :
    ((List.finRange 8).flatMap fun a ↦ (List.finRange 8).filter (adj0 a)).length = 24 := by
  decide

private lemma fin8_flatMap_length {α : Type*} (f : Fin 8 → List α) :
    ((List.finRange 8).flatMap f).length =
      (f 0).length + (f 1).length + (f 2).length + (f 3).length +
      (f 4).length + (f 5).length + (f 6).length + (f 7).length := by
  rw [List.length_flatMap]
  change (f 0).length + ((f 1).length + ((f 2).length + ((f 3).length +
    ((f 4).length + ((f 5).length + ((f 6).length + ((f 7).length + 0))))))) = _
  simp only [Nat.add_zero, Nat.add_assoc]

private lemma filter_finRange_eq_zero (p : Fin 8 → Bool) (hp : ∀ y, p y = false) :
    ((List.finRange 8).filter p).length = 0 := by
  rw [List.filter_eq_nil_iff.mpr fun y _ ↦ by rw [hp]; exact Bool.false_ne_true]
  rfl

private lemma flatMap_filter_eq_zero (p : Fin 8 → Fin 8 → Bool) (hp : ∀ m₂ y, p m₂ y = false) :
    ((List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (p m₂)).length = 0 := by
  rw [fin8_flatMap_length,
    filter_finRange_eq_zero (p 0) (hp 0), filter_finRange_eq_zero (p 1) (hp 1),
    filter_finRange_eq_zero (p 2) (hp 2), filter_finRange_eq_zero (p 3) (hp 3),
    filter_finRange_eq_zero (p 4) (hp 4), filter_finRange_eq_zero (p 5) (hp 5),
    filter_finRange_eq_zero (p 6) (hp 6), filter_finRange_eq_zero (p 7) (hp 7)]

private lemma ex0_row_0 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 0 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 0 0) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 0 2) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 0 4) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 0 5) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 0 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 0 7) (fun _ _ ↦ rfl)]
  have h1 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 0 1 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 0 1 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 1 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 1 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 1 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 1 6) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 1 7) (fun _ ↦ rfl)]
    have e3 : ((List.finRange 8).filter (rel0 0 1 3)).length = 1 := rfl
    have e4 : ((List.finRange 8).filter (rel0 0 1 4)).length = 1 := rfl
    rw [e3, e4]
  have h3 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 0 3 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 0 3 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 3 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 3 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 3 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 3 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 3 6) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 0 3 7) (fun _ ↦ rfl)]
    have e4 : ((List.finRange 8).filter (rel0 0 3 4)).length = 1 := rfl
    rw [e4]
  rw [h1, h3]

private lemma ex0_row_1 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 1 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 1 1) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 1 3) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 1 4) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 1 5) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 1 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 1 7) (fun _ _ ↦ rfl)]
  have h0 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 1 0 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 1 0 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 0 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 0 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 0 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 0 6) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 0 7) (fun _ ↦ rfl)]
    have e2 : ((List.finRange 8).filter (rel0 1 0 2)).length = 1 := rfl
    have e5 : ((List.finRange 8).filter (rel0 1 0 5)).length = 1 := rfl
    rw [e2, e5]
  have h2 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 1 2 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 1 2 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 2 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 2 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 2 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 2 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 2 6) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 1 2 7) (fun _ ↦ rfl)]
    have e5 : ((List.finRange 8).filter (rel0 1 2 5)).length = 1 := rfl
    rw [e5]
  rw [h0, h2]

private lemma ex0_row_2 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 2 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 2 0) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 2 2) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 2 4) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 2 5) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 2 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 2 7) (fun _ _ ↦ rfl)]
  have h1 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 2 1 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 2 1 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 1 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 1 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 1 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 1 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 1 7) (fun _ ↦ rfl)]
    have e3 : ((List.finRange 8).filter (rel0 2 1 3)).length = 1 := rfl
    have e6 : ((List.finRange 8).filter (rel0 2 1 6)).length = 1 := rfl
    rw [e3, e6]
  have h3 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 2 3 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 2 3 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 3 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 3 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 3 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 3 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 3 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 2 3 7) (fun _ ↦ rfl)]
    have e6 : ((List.finRange 8).filter (rel0 2 3 6)).length = 1 := rfl
    rw [e6]
  rw [h1, h3]

private lemma ex0_row_3 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 3 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 3 1) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 3 3) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 3 4) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 3 5) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 3 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 3 7) (fun _ _ ↦ rfl)]
  have h0 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 3 0 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 3 0 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 0 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 0 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 0 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 0 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 0 6) (fun _ ↦ rfl)]
    have e2 : ((List.finRange 8).filter (rel0 3 0 2)).length = 1 := rfl
    have e7 : ((List.finRange 8).filter (rel0 3 0 7)).length = 1 := rfl
    rw [e2, e7]
  have h2 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 3 2 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 3 2 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 2 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 2 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 2 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 2 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 2 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 3 2 6) (fun _ ↦ rfl)]
    have e7 : ((List.finRange 8).filter (rel0 3 2 7)).length = 1 := rfl
    rw [e7]
  rw [h0, h2]

private lemma ex0_row_4 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 4 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 4 1) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 4 2) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 4 3) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 4 4) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 4 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 4 7) (fun _ _ ↦ rfl)]
  have h0 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 4 0 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 4 0 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 0 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 0 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 0 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 0 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 0 6) (fun _ ↦ rfl)]
    have e5 : ((List.finRange 8).filter (rel0 4 0 5)).length = 1 := rfl
    have e7 : ((List.finRange 8).filter (rel0 4 0 7)).length = 1 := rfl
    rw [e5, e7]
  have h5 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 4 5 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 4 5 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 5 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 5 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 5 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 5 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 5 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 4 5 6) (fun _ ↦ rfl)]
    have e7 : ((List.finRange 8).filter (rel0 4 5 7)).length = 1 := rfl
    rw [e7]
  rw [h0, h5]

private lemma ex0_row_5 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 5 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 5 0) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 5 2) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 5 3) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 5 5) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 5 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 5 7) (fun _ _ ↦ rfl)]
  have h1 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 5 1 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 5 1 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 1 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 1 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 1 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 1 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 1 7) (fun _ ↦ rfl)]
    have e4 : ((List.finRange 8).filter (rel0 5 1 4)).length = 1 := rfl
    have e6 : ((List.finRange 8).filter (rel0 5 1 6)).length = 1 := rfl
    rw [e4, e6]
  have h4 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 5 4 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 5 4 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 4 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 4 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 4 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 4 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 4 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 5 4 7) (fun _ ↦ rfl)]
    have e6 : ((List.finRange 8).filter (rel0 5 4 6)).length = 1 := rfl
    rw [e6]
  rw [h1, h4]

private lemma ex0_row_6 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 6 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 6 0) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 6 1) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 6 3) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 6 4) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 6 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 6 7) (fun _ _ ↦ rfl)]
  have h2 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 6 2 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 6 2 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 2 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 2 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 2 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 2 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 2 6) (fun _ ↦ rfl)]
    have e5 : ((List.finRange 8).filter (rel0 6 2 5)).length = 1 := rfl
    have e7 : ((List.finRange 8).filter (rel0 6 2 7)).length = 1 := rfl
    rw [e5, e7]
  have h5 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 6 5 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 6 5 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 5 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 5 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 5 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 5 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 5 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 6 5 6) (fun _ ↦ rfl)]
    have e7 : ((List.finRange 8).filter (rel0 6 5 7)).length = 1 := rfl
    rw [e7]
  rw [h2, h5]

private lemma ex0_row_7 :
    ((List.finRange 8).flatMap fun m₁ ↦
      (List.finRange 8).flatMap fun m₂ ↦ (List.finRange 8).filter (rel0 7 m₁ m₂)).length = 3 := by
  rw [fin8_flatMap_length,
    flatMap_filter_eq_zero (rel0 7 0) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 7 1) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 7 2) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 7 5) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 7 6) (fun _ _ ↦ rfl),
    flatMap_filter_eq_zero (rel0 7 7) (fun _ _ ↦ rfl)]
  have h3 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 7 3 m₂)).length = 2 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 7 3 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 3 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 3 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 3 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 3 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 3 7) (fun _ ↦ rfl)]
    have e4 : ((List.finRange 8).filter (rel0 7 3 4)).length = 1 := rfl
    have e6 : ((List.finRange 8).filter (rel0 7 3 6)).length = 1 := rfl
    rw [e4, e6]
  have h4 : ((List.finRange 8).flatMap fun m₂ ↦
      (List.finRange 8).filter (rel0 7 4 m₂)).length = 1 := by
    rw [fin8_flatMap_length,
      filter_finRange_eq_zero (rel0 7 4 0) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 4 1) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 4 2) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 4 3) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 4 4) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 4 5) (fun _ ↦ rfl),
      filter_finRange_eq_zero (rel0 7 4 7) (fun _ ↦ rfl)]
    have e6 : ((List.finRange 8).filter (rel0 7 4 6)).length = 1 := rfl
    rw [e6]
  rw [h3, h4]

private lemma ex0_valid_0 (m₁ m₂ y : Fin 8) (h : rel0 0 m₁ m₂ y = true) :
    adj0 0 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 0 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 1, 3, 2 | 1, 4, 5 | 3, 4, 7 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 0, _, _ | 2, _, _ | _ + 4, _, _
  | 1, 0, _ | 1, 1, _ | 1, 2, _ | 1, _ + 5, _
  | 1, 3, 0 | 1, 3, 1 | 1, 3, _ + 3
  | 1, 4, 0 | 1, 4, 1 | 1, 4, 2 | 1, 4, 3 | 1, 4, 4 | 1, 4, _ + 6
  | 3, 0, _ | 3, 1, _ | 3, 2, _ | 3, 3, _ | 3, _ + 5, _
  | 3, 4, 0 | 3, 4, 1 | 3, 4, 2 | 3, 4, 3 | 3, 4, 4 | 3, 4, 5 | 3, 4, 6 | 3, 4, _ + 8 => cases h

private lemma ex0_valid_1 (m₁ m₂ y : Fin 8) (h : rel0 1 m₁ m₂ y = true) :
    adj0 1 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 1 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 0, 5, 4 | 0, 2, 3 | 2, 5, 6 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 1, _, _ | _ + 3, _, _
  | 0, 0, _ | 0, 1, _ | 0, 3, _ | 0, 4, _ | 0, _ + 6, _
  | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, _ + 4
  | 0, 5, 0 | 0, 5, 1 | 0, 5, 2 | 0, 5, 3 | 0, 5, _ + 5
  | 2, 0, _ | 2, 1, _ | 2, 2, _ | 2, 3, _ | 2, 4, _ | 2, _ + 6, _
  | 2, 5, 0 | 2, 5, 1 | 2, 5, 2 | 2, 5, 3 | 2, 5, 4 | 2, 5, 5 | 2, 5, _ + 7 => cases h

private lemma ex0_valid_2 (m₁ m₂ y : Fin 8) (h : rel0 2 m₁ m₂ y = true) :
    adj0 2 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 2 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 1, 3, 0 | 1, 6, 5 | 3, 6, 7 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 0, _, _ | 2, _, _ | _ + 4, _, _
  | 1, 0, _ | 1, 1, _ | 1, 2, _ | 1, 4, _ | 1, 5, _ | 1, _ + 7, _
  | 1, 3, _ + 1
  | 1, 6, 0 | 1, 6, 1 | 1, 6, 2 | 1, 6, 3 | 1, 6, 4 | 1, 6, _ + 6
  | 3, 0, _ | 3, 1, _ | 3, 2, _ | 3, 3, _ | 3, 4, _ | 3, 5, _ | 3, _ + 7, _
  | 3, 6, 0 | 3, 6, 1 | 3, 6, 2 | 3, 6, 3 | 3, 6, 4 | 3, 6, 5 | 3, 6, 6 | 3, 6, _ + 8 => cases h

private lemma ex0_valid_3 (m₁ m₂ y : Fin 8) (h : rel0 3 m₁ m₂ y = true) :
    adj0 3 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 3 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 0, 2, 1 | 0, 7, 4 | 2, 7, 6 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 1, _, _ | _ + 3, _, _
  | 0, 0, _ | 0, 1, _ | 0, 3, _ | 0, 4, _ | 0, 5, _ | 0, 6, _ | 0, _ + 8, _
  | 0, 2, 0 | 0, 2, _ + 2
  | 0, 7, 0 | 0, 7, 1 | 0, 7, 2 | 0, 7, 3 | 0, 7, _ + 5
  | 2, 0, _ | 2, 1, _ | 2, 2, _ | 2, 3, _ | 2, 4, _ | 2, 5, _ | 2, 6, _ | 2, _ + 8, _
  | 2, 7, 0 | 2, 7, 1 | 2, 7, 2 | 2, 7, 3 | 2, 7, 4 | 2, 7, 5 | 2, 7, _ + 7 => cases h

private lemma ex0_valid_4 (m₁ m₂ y : Fin 8) (h : rel0 4 m₁ m₂ y = true) :
    adj0 4 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 4 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 0, 5, 1 | 0, 7, 3 | 5, 7, 6 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | _ + 6, _, _
  | 0, 0, _ | 0, 1, _ | 0, 2, _ | 0, 3, _ | 0, 4, _ | 0, 6, _ | 0, _ + 8, _
  | 0, 5, 0 | 0, 5, _ + 2
  | 0, 7, 0 | 0, 7, 1 | 0, 7, 2 | 0, 7, _ + 4
  | 5, 0, _ | 5, 1, _ | 5, 2, _ | 5, 3, _ | 5, 4, _ | 5, 5, _ | 5, 6, _ | 5, _ + 8, _
  | 5, 7, 0 | 5, 7, 1 | 5, 7, 2 | 5, 7, 3 | 5, 7, 4 | 5, 7, 5 | 5, 7, _ + 7 => cases h

private lemma ex0_valid_5 (m₁ m₂ y : Fin 8) (h : rel0 5 m₁ m₂ y = true) :
    adj0 5 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 5 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 1, 4, 0 | 1, 6, 2 | 4, 6, 7 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 0, _, _ | 2, _, _ | 3, _, _ | _ + 5, _, _
  | 1, 0, _ | 1, 1, _ | 1, 2, _ | 1, 3, _ | 1, 5, _ | 1, _ + 7, _
  | 1, 4, _ + 1
  | 1, 6, 0 | 1, 6, 1 | 1, 6, _ + 3
  | 4, 0, _ | 4, 1, _ | 4, 2, _ | 4, 3, _ | 4, 4, _ | 4, 5, _ | 4, _ + 7, _
  | 4, 6, 0 | 4, 6, 1 | 4, 6, 2 | 4, 6, 3 | 4, 6, 4 | 4, 6, 5 | 4, 6, 6 | 4, 6, _ + 8 => cases h

private lemma ex0_valid_6 (m₁ m₂ y : Fin 8) (h : rel0 6 m₁ m₂ y = true) :
    adj0 6 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 6 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 2, 5, 1 | 2, 7, 3 | 5, 7, 4 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 0, _, _ | 1, _, _ | 3, _, _ | 4, _, _ | _ + 6, _, _
  | 2, 0, _ | 2, 1, _ | 2, 2, _ | 2, 3, _ | 2, 4, _ | 2, 6, _ | 2, _ + 8, _
  | 2, 5, 0 | 2, 5, _ + 2
  | 2, 7, 0 | 2, 7, 1 | 2, 7, 2 | 2, 7, _ + 4
  | 5, 0, _ | 5, 1, _ | 5, 2, _ | 5, 3, _ | 5, 4, _ | 5, 5, _ | 5, 6, _ | 5, _ + 8, _
  | 5, 7, 0 | 5, 7, 1 | 5, 7, 2 | 5, 7, 3 | 5, 7, _ + 5 => cases h

private lemma ex0_valid_7 (m₁ m₂ y : Fin 8) (h : rel0 7 m₁ m₂ y = true) :
    adj0 7 m₁ = true ∧ adj0 m₁ y = true ∧ adj0 7 m₂ = true ∧ adj0 m₂ y = true := by
  rcases m₁ with ⟨m₁, _⟩; rcases m₂ with ⟨m₂, _⟩; rcases y with ⟨y, _⟩
  match m₁, m₂, y with
  | 3, 4, 0 | 3, 6, 2 | 4, 6, 5 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 0, _, _ | 1, _, _ | 2, _, _ | _ + 5, _, _
  | 3, 0, _ | 3, 1, _ | 3, 2, _ | 3, 3, _ | 3, 5, _ | 3, _ + 7, _
  | 3, 4, _ + 1
  | 3, 6, 0 | 3, 6, 1 | 3, 6, _ + 3
  | 4, 0, _ | 4, 1, _ | 4, 2, _ | 4, 3, _ | 4, 4, _ | 4, 5, _ | 4, _ + 7, _
  | 4, 6, 0 | 4, 6, 1 | 4, 6, 2 | 4, 6, 3 | 4, 6, 4 | 4, 6, _ + 6 => cases h

/-- `rel0` encodes `24` valid quadratic relations between arrows of `adj0`. -/
theorem ex0_card_rels :
    ((List.finRange 8).flatMap fun x ↦
      (List.finRange 8).flatMap fun m₁ ↦
        (List.finRange 8).flatMap fun m₂ ↦
          (List.finRange 8).filter (rel0 x m₁ m₂)).length = 24 ∧
    (∀ x m₁ m₂ y : Fin 8, rel0 x m₁ m₂ y = true →
      adj0 x m₁ = true ∧ adj0 m₁ y = true ∧ adj0 x m₂ = true ∧ adj0 m₂ y = true) := by
  refine ⟨?_, ?_⟩
  · rw [fin8_flatMap_length, ex0_row_0, ex0_row_1, ex0_row_2, ex0_row_3,
      ex0_row_4, ex0_row_5, ex0_row_6, ex0_row_7]
  · intro x m₁ m₂ y h
    rcases x with ⟨x, hx⟩
    match x with
    | 0 => exact ex0_valid_0 m₁ m₂ y h
    | 1 => exact ex0_valid_1 m₁ m₂ y h
    | 2 => exact ex0_valid_2 m₁ m₂ y h
    | 3 => exact ex0_valid_3 m₁ m₂ y h
    | 4 => exact ex0_valid_4 m₁ m₂ y h
    | 5 => exact ex0_valid_5 m₁ m₂ y h
    | 6 => exact ex0_valid_6 m₁ m₂ y h
    | 7 => exact ex0_valid_7 m₁ m₂ y h
    | n + 8 => exact absurd hx (Nat.not_lt.mpr (Nat.le_add_left 8 n))

/-- Example `ex:pres_0` satisfies all converse presentation hypotheses `i`--`iii'` and `v`. -/
theorem ex0_isConversePresentation : IsConversePresentation (SchurianRel adj0 rel0) :=
  isConversePresentation_of_checkPresV adj0 nbrs0 nbrs0 rel0 (by decide) (by decide)

/-- The involutive non-degenerate quiver-theoretic YBM constructed from `ex:pres_0`. -/
@[expose] noncomputable def ex0_ybm :
    FixedHom (tensor (inferInstance : Quiver (SchurianAdj 8 adj0)) inferInstance)
      (tensor (inferInstance : Quiver (SchurianAdj 8 adj0)) inferInstance) :=
  converseYBM ex0_isConversePresentation

/-- `ex0_ybm` is a quiver-theoretic Yang--Baxter map. -/
theorem ex0_isYangBaxterMap : IsYangBaxterMap ex0_ybm :=
  isYangBaxterMap_converseYBM ex0_isConversePresentation

/-- `ex0_ybm` is involutive. -/
theorem ex0_isInvolutive : IsInvolutive ex0_ybm :=
  isInvolutive_converseYBM ex0_isConversePresentation

/-- `ex0_ybm` is non-degenerate. -/
theorem ex0_isNondegenerate : IsNondegenerate ex0_ybm :=
  isNondegenerate_converseYBM ex0_isConversePresentation

/-- Structure category equivalence `StructCat ex0_ybm ≌ Quotient (SchurianRel adj0 rel0)`. -/
@[expose] noncomputable def ex0_structCatEquiv :
    StructCat ex0_ybm ≌ CategoryTheory.Quotient (SchurianRel adj0 rel0) :=
  structCatEquivOfConverse ex0_isConversePresentation

end Example0

/-! ### 4. Example `ex:pres_1` (`3` vertices, `6` arrows, `3` relations) -/

section Example1

/-- Adjacency matrix of the bidirectional `3`-cycle quiver (`ex:pres_1`), with vertices `{1,2,3}`
represented as `0, 1, 2` in `Fin 3`. -/
@[expose] def adj1 (a b : Fin 3) : Bool := a != b

private def nbrs1 (a : Fin 3) : List (Fin 3) := (List.finRange 3).filter (· != a)

/-- Generating `3` quadratic relations of `ex:pres_1`. -/
@[expose] def rel1 (x m₁ m₂ y : Fin 3) : Bool :=
  match x.val, m₁.val, m₂.val, y.val with
  | 0, 1, 2, 0 | 1, 2, 0, 1 | 2, 0, 1, 2 => true
  | _, _, _, _ => false

/-- `SchurianAdj 3 adj1` is nontrivial. -/
theorem ex1_nontrivial : Nontrivial (SchurianAdj 3 adj1) :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- `adj1` and `rel1` encode `6` arrows and `3` valid quadratic relations. -/
theorem ex1_card_arrows_and_rels :
    ((List.finRange 3).flatMap fun a ↦ (List.finRange 3).filter (adj1 a)).length = 6 ∧
    ((List.finRange 3).flatMap fun x ↦
      (List.finRange 3).flatMap fun m₁ ↦
        (List.finRange 3).flatMap fun m₂ ↦
          (List.finRange 3).filter (rel1 x m₁ m₂)).length = 3 ∧
    (∀ x m₁ m₂ y : Fin 3, rel1 x m₁ m₂ y = true →
      adj1 x m₁ = true ∧ adj1 m₁ y = true ∧ adj1 x m₂ = true ∧ adj1 m₂ y = true) := by
  decide

/-- Every vertex in `ex:pres_1` has out-degree at most `2`. -/
theorem ex1_outDegree_le_two : ∀ ⦃lam : SchurianAdj 3 adj1⦄ (a b c : Quiver.Star lam),
    a = b ∨ a = c ∨ b = c := by
  intro lam a b c
  have h : ∀ (x a b c : Fin 3), adj1 x a = true → adj1 x b = true → adj1 x c = true →
      a = b ∨ a = c ∨ b = c := by decide
  rcases h lam.val a.1.val b.1.val c.1.val a.2.down b.2.down c.2.down with heq | heq | heq
  · exact Or.inl (star_eq_of_val_eq heq)
  · exact Or.inr (Or.inl (star_eq_of_val_eq heq))
  · exact Or.inr (Or.inr (star_eq_of_val_eq heq))

/-- Example `ex:pres_1` satisfies all converse presentation hypotheses `i`--`iii'` and `v`. -/
theorem ex1_isConversePresentation : IsConversePresentation (SchurianRel adj1 rel1) :=
  isConversePresentation_of_checkPres adj1 nbrs1 nbrs1 rel1 (by decide)
    (isConverse_cond_v_of_outDegree_le_two _ ex1_outDegree_le_two)

/-- The involutive non-degenerate quiver-theoretic YBM constructed from `ex:pres_1`. -/
@[expose] noncomputable def ex1_ybm :
    FixedHom (tensor (inferInstance : Quiver (SchurianAdj 3 adj1)) inferInstance)
      (tensor (inferInstance : Quiver (SchurianAdj 3 adj1)) inferInstance) :=
  converseYBM ex1_isConversePresentation

/-- `ex1_ybm` is a quiver-theoretic Yang--Baxter map. -/
theorem ex1_isYangBaxterMap : IsYangBaxterMap ex1_ybm :=
  isYangBaxterMap_converseYBM ex1_isConversePresentation

/-- `ex1_ybm` is involutive. -/
theorem ex1_isInvolutive : IsInvolutive ex1_ybm :=
  isInvolutive_converseYBM ex1_isConversePresentation

/-- `ex1_ybm` is non-degenerate. -/
theorem ex1_isNondegenerate : IsNondegenerate ex1_ybm :=
  isNondegenerate_converseYBM ex1_isConversePresentation

/-- Structure category equivalence `StructCat ex1_ybm ≌ Quotient (SchurianRel adj1 rel1)`. -/
@[expose] noncomputable def ex1_structCatEquiv :
    StructCat ex1_ybm ≌ CategoryTheory.Quotient (SchurianRel adj1 rel1) :=
  structCatEquivOfConverse ex1_isConversePresentation

end Example1

/-! ### 5. Example `ex:pres_2` (`4` vertices, `8` arrows, `4` relations) -/

section Example2

/-- Adjacency matrix of the bidirectional `4`-cycle quiver (`ex:pres_2`), with vertices
`{1, 2, 3, 4}` represented as `0, 1, 2, 3` in `Fin 4`. -/
@[expose] def adj2 (a b : Fin 4) : Bool := b == a + 1 || a == b + 1

private def nbrs2 (a : Fin 4) : List (Fin 4) := [a + 1, a - 1]

/-- Generating `4` quadratic relations of `ex:pres_2`. -/
@[expose] def rel2 (x m₁ m₂ y : Fin 4) : Bool :=
  match x.val, m₁.val, m₂.val, y.val with
  | 0, 1, 3, 2 | 1, 2, 0, 3 | 2, 3, 1, 0 | 3, 0, 2, 1 => true
  | _, _, _, _ => false

/-- `SchurianAdj 4 adj2` is nontrivial. -/
theorem ex2_nontrivial : Nontrivial (SchurianAdj 4 adj2) :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- `adj2` and `rel2` encode `8` arrows and `4` valid quadratic relations. -/
theorem ex2_card_arrows_and_rels :
    ((List.finRange 4).flatMap fun a ↦ (List.finRange 4).filter (adj2 a)).length = 8 ∧
    ((List.finRange 4).flatMap fun x ↦
      (List.finRange 4).flatMap fun m₁ ↦
        (List.finRange 4).flatMap fun m₂ ↦
          (List.finRange 4).filter (rel2 x m₁ m₂)).length = 4 ∧
    (∀ x m₁ m₂ y : Fin 4, rel2 x m₁ m₂ y = true →
      adj2 x m₁ = true ∧ adj2 m₁ y = true ∧ adj2 x m₂ = true ∧ adj2 m₂ y = true) := by
  decide

/-- Every vertex in `ex:pres_2` has out-degree at most `2`. -/
theorem ex2_outDegree_le_two : ∀ ⦃lam : SchurianAdj 4 adj2⦄ (a b c : Quiver.Star lam),
    a = b ∨ a = c ∨ b = c := by
  intro lam a b c
  have h : ∀ (x a b c : Fin 4), adj2 x a = true → adj2 x b = true → adj2 x c = true →
      a = b ∨ a = c ∨ b = c := by decide
  rcases h lam.val a.1.val b.1.val c.1.val a.2.down b.2.down c.2.down with heq | heq | heq
  · exact Or.inl (star_eq_of_val_eq heq)
  · exact Or.inr (Or.inl (star_eq_of_val_eq heq))
  · exact Or.inr (Or.inr (star_eq_of_val_eq heq))

/-- Example `ex:pres_2` satisfies all converse presentation hypotheses `i`--`iii'` and `v`. -/
theorem ex2_isConversePresentation : IsConversePresentation (SchurianRel adj2 rel2) :=
  isConversePresentation_of_checkPres adj2 nbrs2 nbrs2 rel2 (by decide)
    (isConverse_cond_v_of_outDegree_le_two _ ex2_outDegree_le_two)

/-- The involutive non-degenerate quiver-theoretic YBM constructed from `ex:pres_2`. -/
@[expose] noncomputable def ex2_ybm :
    FixedHom (tensor (inferInstance : Quiver (SchurianAdj 4 adj2)) inferInstance)
      (tensor (inferInstance : Quiver (SchurianAdj 4 adj2)) inferInstance) :=
  converseYBM ex2_isConversePresentation

/-- `ex2_ybm` is a quiver-theoretic Yang--Baxter map. -/
theorem ex2_isYangBaxterMap : IsYangBaxterMap ex2_ybm :=
  isYangBaxterMap_converseYBM ex2_isConversePresentation

/-- `ex2_ybm` is involutive. -/
theorem ex2_isInvolutive : IsInvolutive ex2_ybm :=
  isInvolutive_converseYBM ex2_isConversePresentation

/-- `ex2_ybm` is non-degenerate. -/
theorem ex2_isNondegenerate : IsNondegenerate ex2_ybm :=
  isNondegenerate_converseYBM ex2_isConversePresentation

/-- Structure category equivalence `StructCat ex2_ybm ≌ Quotient (SchurianRel adj2 rel2)`. -/
@[expose] noncomputable def ex2_structCatEquiv :
    StructCat ex2_ybm ≌ CategoryTheory.Quotient (SchurianRel adj2 rel2) :=
  structCatEquivOfConverse ex2_isConversePresentation

end Example2

end Papers.arxiv_2503_10327
