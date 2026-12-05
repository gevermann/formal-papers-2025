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
public import Papers.arxiv_2503_10327.YBMStarPres

/-!
# Converse Presentation of the YBM Structure Category

Formalization of the final Remark of Section 6.1 (`main.tex`,
lines 1794--1801) of Davide Ferri and Youichi Shibukawa, *Structure groupoids of quiver-theoretic
Yang--Baxter maps* (`arXiv:2503.10327`): for every involutive non-degenerate quiver-theoretic
Yang--Baxter map `σ` on a quiver `(V, Q)`, the homogeneous star presentation `ybmStarRel hND.1`
of its structure category `StructCat σ ≌ Quotient (ybmStarRel hND.1)` satisfies all converse
presentation axioms `i`--`iii'` and `v` (`isConversePresentation_ybmStarRel`), and the YBM
constructed from that presentation via `converseYBM` coincides identically with `σ`
(`converseYBM_ybmStarRel_eq`), proved under standard Lean axioms. All declarations live inside
`namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Converse presentation of `ybmStarRel`**: `isConversePresentation_ybmStarRel`.
* **Operation identifications**: `convZ_ybmStarRel`, `convStarTotal_ybmStarRel`,
  `convZ'_ybmStarRel`, `convBulletTotal_ybmStarRel`.
* **Round-trip recovery**: `converseYBM_ybmStarRel_eq`.
* **Nontrivial witness**: `isConversePresentation_codiscreteBoolXorYBM`,
  `witness_codiscreteBoolXorYBM_converse`.

## Source correspondence

* `main.tex` (Section 6.1, final Remark, lines 1794--1801):
  - Presentation of `𝒞(σ)` satisfies `i`--`iii'` and `v`: `isConversePresentation_ybmStarRel`.
  - Recovered YBM equals `σ`: `convZ_ybmStarRel`, `convStarTotal_ybmStarRel`,
    `converseYBM_ybmStarRel_eq`.

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

section YBMConverseStruct

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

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

private lemma ybmStarRel_symm {hLND : IsLeftNondegenerate σ} {X Y : Paths V} {p q : X ⟶ Y}
    (h : ybmStarRel hLND p q) : ybmStarRel hLND q p := by
  cases h with
  | swap x y xy yx hne hxy hyx => exact ybmStarRel.swap y x yx xy (Ne.symm hne) hyx hxy

private lemma symRel_ybmStarRel_iff {hLND : IsLeftNondegenerate σ} {X Y : Paths V}
    (p q : X ⟶ Y) : SymRel (ybmStarRel hLND) p q ↔ ybmStarRel hLND p q :=
  ⟨fun h ↦ h.elim id ybmStarRel_symm, Or.inl⟩

private lemma ybmStarRel_elim {hLND : IsLeftNondegenerate σ} {a d : V} {p q : Quiver.Path a d}
    (h : ybmStarRel hLND (p : (Paths.of V).obj a ⟶ (Paths.of V).obj d) q) :
    ∃ (b c : V) (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d),
      Quiver.Star.mk x ≠ Quiver.Star.mk y ∧
      p = (Paths.of V).map x ≫ (Paths.of V).map xy ∧
      q = (Paths.of V).map y ≫ (Paths.of V).map yx ∧
      ybmStarTotal hLND x y = ⟨d, xy⟩ ∧ ybmStarTotal hLND y x = ⟨d, yx⟩ := by
  cases h with
  | swap x y xy yx hne hxy hyx => exact ⟨_, _, x, y, xy, yx, hne, rfl, rfl, hxy, hyx⟩

private lemma symRel_ybmStarRel_twoPath_iff {hLND : IsLeftNondegenerate σ}
    {x m₁ m₂ y : V} (a : x ⟶ m₁) (v : m₁ ⟶ y) (b : x ⟶ m₂) (w : m₂ ⟶ y) :
    SymRel (ybmStarRel hLND)
        ((Paths.of V).map a ≫ (Paths.of V).map v)
        ((Paths.of V).map b ≫ (Paths.of V).map w) ↔
      Quiver.Star.mk a ≠ Quiver.Star.mk b ∧
      ybmStarTotal hLND a b = ⟨y, v⟩ ∧ ybmStarTotal hLND b a = ⟨y, w⟩ := by
  rw [symRel_ybmStarRel_iff]
  constructor
  · intro h
    obtain ⟨_, _, x', y', xy', yx', hne, hp, hq, hxy', hyx'⟩ := ybmStarRel_elim h
    obtain ⟨hx, hv⟩ := (twoPath_eq_iff a v x' xy').mp hp
    obtain ⟨hy, hw⟩ := (twoPath_eq_iff b w y' yx').mp hq
    obtain ⟨rfl, hx'⟩ := Sigma.mk.inj hx; obtain rfl := eq_of_heq hx'
    obtain ⟨rfl, hy'⟩ := Sigma.mk.inj hy; obtain rfl := eq_of_heq hy'
    obtain rfl := eq_of_heq (Sigma.mk.inj hv).2
    obtain rfl := eq_of_heq (Sigma.mk.inj hw).2
    exact ⟨hne, hxy', hyx'⟩
  · rintro ⟨hne, hxy, hyx⟩
    exact ybmStarRel.swap a b v w hne hxy hyx

private lemma star_mk_homOfEq {a b c : V} (x : a ⟶ b) (h : b = c) :
    (⟨c, Quiver.homOfEq x rfl h⟩ : Quiver.Star a) = ⟨b, x⟩ := by
  subst h; rfl

private lemma total_mk_homOfEq_left {a₁ a₂ b : V} (f : a₁ ⟶ b) (h : a₁ = a₂) :
    (Quiver.Total.mk a₂ b (Quiver.homOfEq f h rfl) : Quiver.Total V) =
      Quiver.Total.mk a₁ b f := by
  subst h; rfl

private lemma ybmBulletTotal_of_ybmStarTotal (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ)
    {d m₁ m₂ mu : V} {v : d ⟶ m₁} {w : d ⟶ m₂} {x : m₁ ⟶ mu} {y : m₂ ⟶ mu}
    (h1 : ybmStarTotal hLND v w = ⟨mu, x⟩) (h2 : ybmStarTotal hLND w v = ⟨mu, y⟩) :
    ybmBulletTotal hRND x y = ⟨d, v⟩ ∧ ybmBulletTotal hRND y x = ⟨d, w⟩ := by
  have hstar_eq : (⟨midVertex σ v x, lAct σ v x⟩ : Quiver.Star d) = ⟨m₂, w⟩ := by
    have hl := lAct_ybmStarTotal hLND v w
    rwa [h1, leftActMap_apply] at hl
  have htot : (Quiver.Total.mk m₂ mu y : Quiver.Total V) =
      Quiver.Total.mk (midVertex σ v x) mu (rAct σ v x) := by
    have hbase := ybmStarTotal_symm_rAct_total hInv hLND v w
    have hcast1 : ∀ (s : Quiver.Star m₁), s = ⟨mu, x⟩ →
        (Quiver.Total.mk (midVertex σ v s.2) s.1 (rAct σ v s.2) : Quiver.Total V) =
          Quiver.Total.mk (midVertex σ v x) mu (rAct σ v x) := by
      rintro _ rfl; rfl
    have hcast2 : ∀ (t : Quiver.Star m₂), t = ⟨mu, y⟩ →
        (Quiver.Total.mk m₂ t.1 t.2 : Quiver.Total V) = Quiver.Total.mk m₂ mu y := by
      rintro _ rfl; rfl
    exact (hcast2 _ h2).symm.trans (hbase.trans (hcast1 _ h1))
  have hcostar_eq : (⟨m₂, y⟩ : Quiver.Costar mu) = ⟨midVertex σ v x, rAct σ v x⟩ := by
    obtain ⟨hm, _, hy⟩ := Quiver.Total.ext_iff.mp htot
    dsimp at hm hy
    exact Sigma.ext hm hy
  have hby : ybmBulletTotal hRND x y = ⟨d, v⟩ := by
    have hcast : ∀ (u : Quiver.Costar mu), u = ⟨midVertex σ v x, rAct σ v x⟩ →
        ybmBulletTotal hRND x u.2 = ⟨d, v⟩ := by
      rintro _ rfl; exact ybmBulletTotal_rAct hRND v x
    exact hcast ⟨m₂, y⟩ hcostar_eq
  have hbx : ybmBulletTotal hRND y x = ⟨d, w⟩ := by
    have hcast : ∀ (m' : V) (y' : m' ⟶ mu) (w' : d ⟶ m'),
        (⟨m', y'⟩ : Quiver.Costar mu) = ⟨midVertex σ v x, rAct σ v x⟩ →
        (⟨m', w'⟩ : Quiver.Star d) = ⟨midVertex σ v x, lAct σ v x⟩ →
        ybmBulletTotal hRND y' x = ⟨d, w'⟩ := by
      rintro _ _ _ h1' h2'
      obtain ⟨rfl, hy'⟩ := Sigma.mk.inj h1'; obtain rfl := eq_of_heq hy'
      obtain ⟨_, hw'⟩ := Sigma.mk.inj h2'; obtain rfl := eq_of_heq hw'
      exact ybmBulletTotal_rAct_symm hInv hRND v x
    exact hcast m₂ y w hcostar_eq hstar_eq.symm
  exact ⟨hby, hbx⟩

private lemma ybmStarTotal_of_ybmBulletTotal (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ)
    {m₁ m₂ mu : V} (x : m₁ ⟶ mu) (y : m₂ ⟶ mu) :
    let d := (ybmBulletTotal hRND x y).1
    let v : d ⟶ m₁ := (ybmBulletTotal hRND x y).2
    let hd := ybmBulletTotal_source_eq hInv hRND x y
    let w : d ⟶ m₂ := Quiver.homOfEq (ybmBulletTotal hRND y x).2 hd.symm rfl
    ybmStarTotal hLND v w = ⟨mu, x⟩ ∧ ybmStarTotal hLND w v = ⟨mu, y⟩ := by
  intro d v hd w
  have htot_w : (Quiver.Total.mk d m₂ w : Quiver.Total V) =
      Quiver.Total.mk d (midVertex σ v x) (lAct σ v x) :=
    (total_mk_homOfEq_left (ybmBulletTotal hRND y x).2 hd.symm).trans
      (ybmBulletTotal_symm_lAct_total hInv hRND x y)
  have hstar_w : (⟨m₂, w⟩ : Quiver.Star d) = ⟨midVertex σ v x, lAct σ v x⟩ := by
    obtain ⟨_, hm, hw⟩ := Quiver.Total.ext_iff.mp htot_w
    dsimp at hm hw
    exact Sigma.ext hm hw
  have hcostar_y : (⟨midVertex σ v x, rAct σ v x⟩ : Quiver.Costar mu) = ⟨m₂, y⟩ := by
    have hr := rAct_ybmBulletTotal hRND x y
    rwa [rightActMap_apply] at hr
  have hvw : ybmStarTotal hLND v w = ⟨mu, x⟩ := by
    have hcast : ∀ (u : Quiver.Star d), u = ⟨midVertex σ v x, lAct σ v x⟩ →
        ybmStarTotal hLND v u.2 = ⟨mu, x⟩ := by
      rintro _ rfl; exact ybmStarTotal_lAct hLND v x
    exact hcast ⟨m₂, w⟩ hstar_w
  have hwv : ybmStarTotal hLND w v = ⟨mu, y⟩ := by
    have hcast : ∀ (m' : V) (w' : d ⟶ m') (y' : m' ⟶ mu),
        (⟨m', w'⟩ : Quiver.Star d) = ⟨midVertex σ v x, lAct σ v x⟩ →
        (⟨m', y'⟩ : Quiver.Costar mu) = ⟨midVertex σ v x, rAct σ v x⟩ →
        ybmStarTotal hLND w' v = ⟨mu, y'⟩ := by
      rintro _ _ _ h1' h2'
      obtain ⟨rfl, hw'⟩ := Sigma.mk.inj h1'; obtain rfl := eq_of_heq hw'
      obtain ⟨_, hy'⟩ := Sigma.mk.inj h2'; obtain rfl := eq_of_heq hy'
      exact ybmStarTotal_lAct_symm hInv hLND v x
    exact hcast m₂ w y hstar_w hcostar_y.symm
  exact ⟨hvw, hwv⟩

private lemma ybmStarTotal_self_cond_iii (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {x y : V} (a : x ⟶ y) :
    (∀ v : Quiver.Star y, v ≠ ybmStarTotal hLND a a →
      ∃ (b : Quiver.Star x) (w : b.1 ⟶ v.1),
        b ≠ ⟨y, a⟩ ∧
        SymRel (ybmStarRel hLND) ((Paths.of V).map a ≫ (Paths.of V).map v.2)
          ((Paths.of V).map b.2 ≫ (Paths.of V).map w)) ∧
    (∀ (b : Quiver.Star x) (w : b.1 ⟶ (ybmStarTotal hLND a a).1),
      SymRel (ybmStarRel hLND)
          ((Paths.of V).map a ≫ (Paths.of V).map (ybmStarTotal hLND a a).2)
          ((Paths.of V).map b.2 ≫ (Paths.of V).map w) →
        b = ⟨y, a⟩ ∧ w ≍ (ybmStarTotal hLND a a).2) := by
  refine ⟨fun v hv ↦ ?_, fun b w hrel ↦ ?_⟩
  · refine ⟨leftActMap σ a v, rAct σ a v.2, ?_, ?_⟩
    · intro heq
      obtain ⟨hm, hl⟩ := Sigma.mk.inj heq
      have hcast : ∀ {m : V} (u : x ⟶ m), m = y → u ≍ a →
          ybmStarTotal hLND a u = ybmStarTotal hLND a a := by
        rintro _ _ rfl h'; rw [eq_of_heq h']
      have hv_eq : v = ybmStarTotal hLND a a :=
        (ybmStarTotal_lAct hLND a v.2).symm.trans (hcast _ hm hl)
      exact hv hv_eq
    · refine Or.inl (ybmStarRel.swap a (leftActMap σ a v).2 v.2 (rAct σ a v.2) ?_
        (ybmStarTotal_lAct hLND a v.2) (ybmStarTotal_lAct_symm hInv hLND a v.2))
      intro heq
      obtain ⟨hm, hl⟩ := Sigma.mk.inj heq.symm
      have hcast : ∀ {m : V} (u : x ⟶ m), m = y → u ≍ a →
          ybmStarTotal hLND a u = ybmStarTotal hLND a a := by
        rintro _ _ rfl h'; rw [eq_of_heq h']
      exact hv ((ybmStarTotal_lAct hLND a v.2).symm.trans (hcast _ hm hl))
  · obtain ⟨hne, hxy, _⟩ := (symRel_ybmStarRel_twoPath_iff a _ b.2 w).mp hrel
    exact absurd (ybmStarTotal_inj hLND a hxy).symm hne

private lemma ybmBulletTotal_self_cond_iii_op (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ)
    {x y : V} (a : x ⟶ y) :
    (∀ v : Quiver.Costar x, v ≠ ybmBulletTotal hRND a a →
      ∃ (b : Quiver.Costar y) (w : v.1 ⟶ b.1),
        b ≠ ⟨x, a⟩ ∧
        SymRel (ybmStarRel hLND) ((Paths.of V).map v.2 ≫ (Paths.of V).map a)
          ((Paths.of V).map w ≫ (Paths.of V).map b.2)) ∧
    (∀ (b : Quiver.Costar y) (w : (ybmBulletTotal hRND a a).1 ⟶ b.1),
      SymRel (ybmStarRel hLND)
          ((Paths.of V).map (ybmBulletTotal hRND a a).2 ≫ (Paths.of V).map a)
          ((Paths.of V).map w ≫ (Paths.of V).map b.2) →
        b = ⟨x, a⟩ ∧ w ≍ (ybmBulletTotal hRND a a).2) := by
  refine ⟨fun v hv ↦ ?_, fun b w hrel ↦ ?_⟩
  · have hne : rightActMap σ a v ≠ ⟨x, a⟩ := by
      intro heq
      obtain ⟨hm, hr⟩ := Sigma.mk.inj heq
      have hcast : ∀ {m : V} (u : m ⟶ y), m = x → u ≍ a →
          ybmBulletTotal hRND a u = ybmBulletTotal hRND a a := by
        rintro _ _ rfl h'; rw [eq_of_heq h']
      exact hv ((ybmBulletTotal_rAct hRND v.2 a).symm.trans (hcast _ hm hr))
    refine ⟨rightActMap σ a v, lAct σ v.2 a, hne,
      Or.inl (ybmStarRel.swap v.2 (lAct σ v.2 a) a (rightActMap σ a v).2 ?_
        (ybmStarTotal_lAct hLND v.2 a) (ybmStarTotal_lAct_symm hInv hLND v.2 a))⟩
    intro heq
    obtain ⟨hm, hw⟩ := Sigma.mk.inj heq
    have hcast : ∀ (m : V) (w' : v.1 ⟶ m), x = m → v.2 ≍ w' →
        ∀ (r' : m ⟶ y), ybmStarTotal hLND v.2 w' = ⟨y, a⟩ →
          ybmStarTotal hLND w' v.2 = ⟨y, r'⟩ →
          (⟨m, r'⟩ : Quiver.Costar y) = ⟨x, a⟩ := by
      rintro _ _ rfl h' r' h1 h2
      obtain rfl := eq_of_heq h'
      have ha : (⟨y, a⟩ : Quiver.Star x) = ⟨y, r'⟩ := h1.symm.trans h2
      obtain ⟨_, har⟩ := Sigma.mk.inj ha
      rw [eq_of_heq har]
    exact hne (hcast _ _ hm hw _ (ybmStarTotal_lAct hLND v.2 a)
      (ybmStarTotal_lAct_symm hInv hLND v.2 a))
  · obtain ⟨_, h1, h2⟩ := (symRel_ybmStarRel_twoPath_iff _ a w b.2).mp hrel
    obtain ⟨hby, hbx⟩ := ybmBulletTotal_of_ybmStarTotal hInv hLND hRND h1 h2
    have hb : b = ⟨x, a⟩ := ybmBulletTotal_inj hRND a hby
    have hcast : ∀ (b' : Quiver.Costar y) (w' : (ybmBulletTotal hRND a a).1 ⟶ b'.1),
        b' = ⟨x, a⟩ → ybmBulletTotal hRND b'.2 a = ⟨(ybmBulletTotal hRND a a).1, w'⟩ →
        w' ≍ (ybmBulletTotal hRND a a).2 := by
      rintro _ w' rfl hbw
      exact (Sigma.mk.inj (hbw.symm.trans (by rfl))).2
    exact ⟨hb, hcast b w hb hbx⟩

private lemma isConversePresentation_ybmStarRel_aux (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ) :
    IsConversePresentation (ybmStarRel hLND) where
  cond_i_len := by
    intro _ _ _ _ h
    cases h with
    | swap x y xy yx _ _ _ => exact ⟨_, _, x, xy, y, yx, rfl, rfl⟩
  cond_i_unique := by
    intro X Y p q₁ q₂ h₁ h₂
    rw [symRel_ybmStarRel_iff] at h₁ h₂
    let x : V := X; let y : V := Y
    obtain ⟨_, _, a₁, b₁, ab₁, ba₁, _, hp₁, hq₁, h_ab₁, h_ba₁⟩ :=
      ybmStarRel_elim (p := (p : Quiver.Path x y)) h₁
    obtain ⟨_, _, a₂, b₂, ab₂, ba₂, _, hp₂, hq₂, h_ab₂, h_ba₂⟩ :=
      ybmStarRel_elim (p := (p : Quiver.Path x y)) h₂
    have hp : ((Paths.of V).map a₁ ≫ (Paths.of V).map ab₁ :
        (Paths.of V).obj x ⟶ (Paths.of V).obj y) =
        (Paths.of V).map a₂ ≫ (Paths.of V).map ab₂ := hp₁.symm.trans hp₂
    obtain ⟨ha, hab⟩ := (twoPath_eq_iff a₁ ab₁ a₂ ab₂).mp hp
    obtain ⟨rfl, ha'⟩ := Sigma.mk.inj ha; obtain rfl := eq_of_heq ha'
    obtain rfl := eq_of_heq (Sigma.mk.inj hab).2
    have hb : Quiver.Star.mk b₁ = Quiver.Star.mk b₂ :=
      ybmStarTotal_inj hLND a₁ (h_ab₁.trans h_ab₂.symm)
    obtain ⟨rfl, hb'⟩ := Sigma.mk.inj hb; obtain rfl := eq_of_heq hb'
    obtain rfl := eq_of_heq (Sigma.mk.inj (h_ba₁.symm.trans h_ba₂)).2
    exact hq₁.trans hq₂.symm
  cond_ii := by
    intro lam a b hab
    let d := (ybmStarTotal hLND a.2 b.2).1
    let xy : a.1 ⟶ d := (ybmStarTotal hLND a.2 b.2).2
    let hd := ybmStarTotal_target_eq hInv hLND a.2 b.2
    let yx : b.1 ⟶ d := Quiver.homOfEq (ybmStarTotal hLND b.2 a.2).2 rfl hd.symm
    refine ⟨⟨d, xy, yx⟩,
      Or.inl (ybmStarRel.swap a.2 b.2 xy yx hab rfl (star_mk_homOfEq _ _).symm), ?_⟩
    rintro ⟨d', v', w'⟩ hrel
    obtain ⟨_, hv, hw⟩ := (symRel_ybmStarRel_twoPath_iff a.2 v' b.2 w').mp hrel
    have hdv : (⟨d, xy⟩ : Quiver.Star a.1) = ⟨d', v'⟩ := hv
    obtain ⟨rfl, hv_heq⟩ := Sigma.mk.inj hdv
    obtain rfl := eq_of_heq hv_heq
    have hdw : (⟨d, yx⟩ : Quiver.Star b.1) = ⟨d, w'⟩ :=
      (star_mk_homOfEq _ _).trans hw
    obtain rfl := eq_of_heq (Sigma.mk.inj hdw).2
    rfl
  cond_ii_op := by
    intro mu a b hab
    let d := (ybmBulletTotal hRND a.2 b.2).1
    let v : d ⟶ a.1 := (ybmBulletTotal hRND a.2 b.2).2
    let hd := ybmBulletTotal_source_eq hInv hRND a.2 b.2
    let w : d ⟶ b.1 := Quiver.homOfEq (ybmBulletTotal hRND b.2 a.2).2 hd.symm rfl
    obtain ⟨hvw, hwv⟩ := ybmStarTotal_of_ybmBulletTotal hInv hLND hRND a.2 b.2
    have hne : Quiver.Star.mk v ≠ Quiver.Star.mk w := by
      intro heq
      obtain ⟨hab1, hvw'⟩ := Sigma.mk.inj heq
      have hcast : ∀ (m₁ m₂ : V) (v' : d ⟶ m₁) (w' : d ⟶ m₂)
          (x' : m₁ ⟶ mu) (y' : m₂ ⟶ mu),
          m₁ = m₂ → v' ≍ w' →
          ybmStarTotal hLND v' w' = ⟨mu, x'⟩ → ybmStarTotal hLND w' v' = ⟨mu, y'⟩ →
          (⟨m₁, x'⟩ : Quiver.Costar mu) = ⟨m₂, y'⟩ := by
        rintro _ _ _ _ _ _ rfl hv' h1 h2
        obtain rfl := eq_of_heq hv'
        obtain ⟨_, hx⟩ := Sigma.mk.inj (h1.symm.trans h2)
        rw [eq_of_heq hx]
      exact hab (hcast a.1 b.1 v w a.2 b.2 hab1 hvw' hvw hwv)
    refine ⟨⟨d, v, w⟩, Or.inl (ybmStarRel.swap v w a.2 b.2 hne hvw hwv), ?_⟩
    rintro ⟨d', v', w'⟩ hrel
    obtain ⟨_, h1, h2⟩ := (symRel_ybmStarRel_twoPath_iff v' a.2 w' b.2).mp hrel
    obtain ⟨hv', hw'⟩ := ybmBulletTotal_of_ybmStarTotal hInv hLND hRND h1 h2
    have hdv : (⟨d, v⟩ : Quiver.Costar a.1) = ⟨d', v'⟩ := hv'
    obtain ⟨rfl, hv_heq⟩ := Sigma.mk.inj hdv
    obtain rfl := eq_of_heq hv_heq
    have htot_w : (Quiver.Total.mk d b.1 w : Quiver.Total V) =
        Quiver.Total.mk d b.1 w' :=
      (total_mk_homOfEq_left (ybmBulletTotal hRND b.2 a.2).2 hd.symm).trans
        (by rw [hw'])
    obtain ⟨_, _, hw_heq⟩ := Quiver.Total.ext_iff.mp htot_w
    obtain rfl := eq_of_heq hw_heq
    rfl
  cond_iii := by
    intro x y a
    refine ⟨ybmStarTotal hLND a a, ybmStarTotal_self_cond_iii hInv hLND a, fun z hz ↦ ?_⟩
    by_contra hne
    obtain ⟨b, w, hba, hrel⟩ := (ybmStarTotal_self_cond_iii hInv hLND a).1 z hne
    exact hba (hz.2 b w hrel).1
  cond_iii_op := by
    intro x y a
    refine ⟨ybmBulletTotal hRND a a, ybmBulletTotal_self_cond_iii_op hInv hLND hRND a,
      fun z hz ↦ ?_⟩
    by_contra hne
    obtain ⟨b, w, hba, hrel⟩ := (ybmBulletTotal_self_cond_iii_op hInv hLND hRND a).1 z hne
    exact hba (hz.2 b w hrel).1
  cond_v := by
    intro lam a b c hab hac hbc d₁ d₂ d₃ d₄ ab ba ac ca bc cb ab_ac ac_ab h1 h2 h3 h4
    obtain ⟨_, h_ab, h_ba⟩ := (symRel_ybmStarRel_twoPath_iff a.2 ab b.2 ba).mp h1
    obtain ⟨_, h_ac, h_ca⟩ := (symRel_ybmStarRel_twoPath_iff a.2 ac c.2 ca).mp h2
    obtain ⟨_, h_bc, h_cb⟩ := (symRel_ybmStarRel_twoPath_iff b.2 bc c.2 cb).mp h3
    obtain ⟨_, h_ab_ac, _⟩ := (symRel_ybmStarRel_twoPath_iff ab ab_ac ac ac_ab).mp h4
    have hrc := (isWeakRC_ybmStar hYBM hInv hLND).rc_law
      (show ybmStar hLND a.2 b.2 = some ⟨d₁, ab⟩ by rw [ybmStar_apply, h_ab])
      (show ybmStar hLND a.2 c.2 = some ⟨d₂, ac⟩ by rw [ybmStar_apply, h_ac])
      (show ybmStar hLND ab ac = some ⟨d₄, ab_ac⟩ by rw [ybmStar_apply, h_ab_ac])
    obtain ⟨yz, yx, rhs, hyz, hyx, hrhs, htot⟩ := hrc
    rw [ybmStar_apply] at hyz hyx
    have hyz' : yz = ⟨d₃, bc⟩ := (Option.some.inj hyz).symm.trans h_bc
    have hyx' : yx = ⟨d₁, ba⟩ := (Option.some.inj hyx).symm.trans h_ba
    revert rhs hrhs htot
    rw [hyx', hyz']
    intro rhs hrhs htot
    rw [ybmStar_apply] at hrhs
    have hne_babc : Quiver.Star.mk ba ≠ Quiver.Star.mk bc := fun heq ↦
      hac (ybmStarTotal_inj hLND b.2 (h_ba.trans (heq.trans h_bc.symm)))
    have h_babc : ybmStarTotal hLND ba bc = ⟨rhs.1, rhs.2⟩ := Option.some.inj hrhs
    have hd5 := ybmStarTotal_target_eq hInv hLND ba bc
    let bc_ba : d₃ ⟶ rhs.1 :=
      Quiver.homOfEq (ybmStarTotal hLND bc ba).2 rfl
        ((congrArg Sigma.fst h_babc).symm.trans hd5).symm
    refine ⟨rhs.1, rhs.2, bc_ba, Or.inl (ybmStarRel.swap ba bc rhs.2 bc_ba hne_babc h_babc
      (star_mk_homOfEq _ _).symm), htot⟩

/-- Final Remark of Section 6.1 (`main.tex`, lines 1794--1801):
for any involutive non-degenerate YBM `σ`, the homogeneous star presentation `ybmStarRel hND.1`
of `StructCat σ` satisfies all converse presentation conditions `i`--`iii'` and `v`. -/
theorem isConversePresentation_ybmStarRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) : IsConversePresentation (ybmStarRel hND.1) :=
  isConversePresentation_ybmStarRel_aux hYBM hInv hND.1 hND.2

/-- Identification of the distinguished outgoing arrow `convZ` for `ybmStarRel hND.1` with
`ybmStarTotal hND.1 a a`. -/
theorem convZ_ybmStarRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {x y : V} (a : x ⟶ y) :
    convZ (isConversePresentation_ybmStarRel hYBM hInv hND) a = ybmStarTotal hND.1 a a := by
  let hR := isConversePresentation_ybmStarRel hYBM hInv hND
  exact (hR.cond_iii a).unique (Classical.choose_spec (hR.cond_iii a).exists)
    (ybmStarTotal_self_cond_iii hInv hND.1 a)

/-- Identification of `convStarTotal` for `ybmStarRel hND.1` with `ybmStarTotal hND.1`. -/
theorem convStarTotal_ybmStarRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    convStarTotal (isConversePresentation_ybmStarRel hYBM hInv hND) x y =
      ybmStarTotal hND.1 x y := by
  let hR := isConversePresentation_ybmStarRel hYBM hInv hND
  by_cases hxy : Quiver.Star.mk x = Quiver.Star.mk y
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hxy
    obtain rfl : x = y := eq_of_heq hx
    change convStarTotal hR x x = ybmStarTotal hND.1 x x
    rw [convStarTotal_self hR x]
    exact convZ_ybmStarRel hYBM hInv hND x
  · obtain ⟨w, hw⟩ := convStarTotal_spec hR x y hxy
    exact ((symRel_ybmStarRel_twoPath_iff x _ y w).mp hw).2.1.symm

/-- Identification of the distinguished incoming arrow `convZ'` for `ybmStarRel hND.1` with
`ybmBulletTotal hND.2 a a`. -/
theorem convZ'_ybmStarRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {x y : V} (a : x ⟶ y) :
    convZ' (isConversePresentation_ybmStarRel hYBM hInv hND) a = ybmBulletTotal hND.2 a a := by
  let hR := isConversePresentation_ybmStarRel hYBM hInv hND
  exact (hR.cond_iii_op a).unique (Classical.choose_spec (hR.cond_iii_op a).exists)
    (ybmBulletTotal_self_cond_iii_op hInv hND.1 hND.2 a)

/-- Identification of `convBulletTotal` for `ybmStarRel hND.1` with `ybmBulletTotal hND.2`. -/
theorem convBulletTotal_ybmStarRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {a b c : V} (x : a ⟶ c) (y : b ⟶ c) :
    convBulletTotal (isConversePresentation_ybmStarRel hYBM hInv hND) x y =
      ybmBulletTotal hND.2 x y := by
  let hR := isConversePresentation_ybmStarRel hYBM hInv hND
  by_cases hxy : Quiver.Costar.mk x = Quiver.Costar.mk y
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hxy
    obtain rfl : x = y := eq_of_heq hx
    change convBulletTotal hR x x = ybmBulletTotal hND.2 x x
    rw [convBulletTotal_self hR x]
    exact convZ'_ybmStarRel hYBM hInv hND x
  · obtain ⟨w, hw⟩ := convBulletTotal_spec hR x y hxy
    obtain ⟨_, h1, h2⟩ := (symRel_ybmStarRel_twoPath_iff _ x w y).mp hw
    exact (ybmBulletTotal_of_ybmStarTotal hInv hND.1 hND.2 h1 h2).1.symm

/-- Final Remark of Section 6.1 (`main.tex`, lines 1794--1801):
the involutive non-degenerate YBM produced by the converse construction from the structure
category presentation `ybmStarRel hND.1` coincides identically with `σ`. -/
theorem converseYBM_ybmStarRel_eq (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) :
    converseYBM (isConversePresentation_ybmStarRel hYBM hInv hND) = σ := by
  let hR := isConversePresentation_ybmStarRel hYBM hInv hND
  rw [FixedHom.ext_iff']
  intro a c ⟨b, x, y⟩
  change converseYBM hR ⟨b, x, y⟩ = σ ⟨b, x, y⟩
  rw [sigma_apply_mk, sigma_apply_mk]
  have hconv_l : convStarTotal hR x (lAct (converseYBM hR) x y) = ⟨c, y⟩ := by
    have h1 := (convLeftEquiv hR x).apply_symm_apply ⟨c, y⟩
    rw [convLeftEquiv_apply, ← leftActMap_converseYBM hR x ⟨c, y⟩, leftActMap_apply] at h1
    exact h1
  have hstar_l : ybmStarTotal hND.1 x (lAct (converseYBM hR) x y) = ⟨c, y⟩ := by
    rw [← convStarTotal_ybmStarRel hYBM hInv hND]
    exact hconv_l
  have hl_mk : Quiver.Star.mk (lAct (converseYBM hR) x y) = Quiver.Star.mk (lAct σ x y) :=
    ybmStarTotal_inj hND.1 x (hstar_l.trans (ybmStarTotal_lAct hND.1 x y).symm)
  have hbul_r : ybmBulletTotal hND.2 y (rAct (converseYBM hR) x y) = Quiver.Costar.mk x := by
    rw [← convBulletTotal_ybmStarRel hYBM hInv hND, rAct_converseYBM]
    exact convBulletTotal_rAct hR x y
  have hr_mk : Quiver.Costar.mk (rAct (converseYBM hR) x y) = Quiver.Costar.mk (rAct σ x y) :=
    ybmBulletTotal_inj hND.2 y (hbul_r.trans (ybmBulletTotal_rAct hND.2 x y).symm)
  exact TensorHom.ext (Sigma.mk.inj hl_mk).1 (Sigma.mk.inj hl_mk).2 (Sigma.mk.inj hr_mk).2

end YBMConverseStruct

section Witness

/-- `codiscreteBoolXorYBM` satisfies the converse presentation axioms via `ybmStarRel`. -/
theorem isConversePresentation_codiscreteBoolXorYBM :
    IsConversePresentation (ybmStarRel isNondegenerate_codiscreteBoolXorYBM.1) :=
  isConversePresentation_ybmStarRel isYangBaxterMap_codiscreteBoolXorYBM
    isInvolutive_codiscreteBoolXorYBM isNondegenerate_codiscreteBoolXorYBM

/-- Nontrivial witness for the Section 6.1 converse remark on `codiscreteBoolXorYBM`:
`CategoryTheory.Codiscrete Bool` is nontrivial, `ybmStarRel` satisfies
`IsConversePresentation`, and `converseYBM` recovers `codiscreteBoolXorYBM`. -/
theorem witness_codiscreteBoolXorYBM_converse :
    Nontrivial (Codiscrete Bool) ∧
      IsConversePresentation (ybmStarRel isNondegenerate_codiscreteBoolXorYBM.1) ∧
      converseYBM isConversePresentation_codiscreteBoolXorYBM = codiscreteBoolXorYBM :=
  ⟨⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg Codiscrete.as h)⟩⟩,
    isConversePresentation_codiscreteBoolXorYBM,
    converseYBM_ybmStarRel_eq isYangBaxterMap_codiscreteBoolXorYBM
      isInvolutive_codiscreteBoolXorYBM isNondegenerate_codiscreteBoolXorYBM⟩

end Witness

end Papers.arxiv_2503_10327
