module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "Incidence Gain Graphs and
   Generalized Quadrangles", arXiv:2502.01805, https://arxiv.org/abs/2502.01805. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01805.Defs

/-!
# Construction `M`, Switching Isomorphism, Chain Lifting, and the Rho Function

Formalizes Construction `M(Γ, φ)` from Subsection 1.2, the switching isomorphism proposition,
chain lifting between `(P, L)` and `M(Γ, φ)` together with backwards walk-gain evaluation, and the
functions `ρ_{b,p}` and `ρ_{b,p,λ}` over a linear space.

## Main declarations

- `Papers.«arxiv-2502.01805».MPoint`, `Papers.«arxiv-2502.01805».MLine`: point and line carriers
  of Construction `M(Γ, φ)`.
- `Papers.«arxiv-2502.01805».switchingIso`: switching induces an incidence isomorphism between
  `M(Γ, φ)` and `M(Γ, ^f φ)`.
- `Papers.«arxiv-2502.01805».liftVertex`, `Papers.«arxiv-2502.01805».liftWalk`,
  `Papers.«arxiv-2502.01805».IsChain`, `Papers.«arxiv-2502.01805».chain_lift_iff`,
  `Papers.«arxiv-2502.01805».chain_lift_label_eq`: chain-lifting correspondence and walk-gain
  formula.
- `Papers.«arxiv-2502.01805».rho`, `Papers.«arxiv-2502.01805».rhoAct`: the `ρ_{b,p}` and
  `ρ_{b,p,λ}` maps on a line `b` with `p ∉ b`.

## Source correspondence

- `main.tex` (`arXiv:2502.01805v1`), Subsection 1.2:
  - Construction `M` (`main.tex:89-97`): `MPoint`, `MLine`, `instMembershipMLine`,
    `instIsIncidenceStructureM`.
  - Proposition (`main.tex:103-126`): `switchingIso`, `switchingIso_isWeakGeneralizedPolygon_iff`.
  - Proposition (`main.tex:130-134`): `liftVertex`, `liftWalk`, `IsChain`, `chain_lift_iff`,
    `chain_lift_label_eq`.
  - The Rho Function (`main.tex:138-151`): `rho`, `rho_eq`, `rhoAct`, `rhoAct_apply`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01805

universe u v w z

/-! ### Construction M(Γ, φ) -/

/-- Point carrier `X ∪ Y` of Construction `M`, consisting of point-type points `x_p` and
line-type points `y_{b, λ}`. -/
inductive MPoint (P : Type u) (L : Type v) (Λ : Type w) : Type (max u v w)
  | x (p : P) : MPoint P L Λ
  | y (b : L) (lam : Λ) : MPoint P L Λ

namespace MPoint

/-- Point-type points `x_p` are injective in `p`. -/
lemma x_inj {P : Type u} {L : Type v} {Λ : Type w} {p q : P} :
    (x p : MPoint P L Λ) = x q ↔ p = q :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ rfl⟩

/-- Line-type points `y_{b, λ}` are injective in `(b, λ)`. -/
lemma y_inj {P : Type u} {L : Type v} {Λ : Type w} {b b' : L} {lam mu : Λ} :
    (y b lam : MPoint P L Λ) = y b' mu ↔ b = b' ∧ lam = mu :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hb, hl⟩ ↦ hb ▸ hl ▸ rfl⟩

/-- No point-type point equals a line-type point. -/
@[simp] lemma x_ne_y {P : Type u} {L : Type v} {Λ : Type w} (p : P) (b : L) (lam : Λ) :
    (x p : MPoint P L Λ) ≠ y b lam := nofun

/-- No line-type point equals a point-type point. -/
@[simp] lemma y_ne_x {P : Type u} {L : Type v} {Λ : Type w} (b : L) (lam : Λ) (p : P) :
    (y b lam : MPoint P L Λ) ≠ x p := nofun

/-- Canonical equivalence between `MPoint P L Λ` and `P ⊕ (L × Λ)`. -/
def equivSum (P : Type u) (L : Type v) (Λ : Type w) :
    MPoint P L Λ ≃ P ⊕ (L × Λ) where
  toFun
    | .x p => .inl p
    | .y b lam => .inr (b, lam)
  invFun
    | .inl p => .x p
    | .inr (b, lam) => .y b lam
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with p | ⟨b, lam⟩ <;> rfl

/-- Evaluation of `MPoint.equivSum` on `x p`. -/
@[simp] lemma equivSum_x {P : Type u} {L : Type v} {Λ : Type w} (p : P) :
    equivSum P L Λ (.x p) = .inl p := rfl

/-- Evaluation of `MPoint.equivSum` on `y b lam`. -/
@[simp] lemma equivSum_y {P : Type u} {L : Type v} {Λ : Type w} (b : L) (lam : Λ) :
    equivSum P L Λ (.y b lam) = .inr (b, lam) := rfl

/-- Decidable equality on `MPoint P L Λ`. -/
instance instDecidableEq {P : Type u} {L : Type v} {Λ : Type w}
    [DecidableEq P] [DecidableEq L] [DecidableEq Λ] : DecidableEq (MPoint P L Λ) :=
  (equivSum P L Λ).decidableEq

/-- `Finite` instance on `MPoint P L Λ`. -/
instance instFinite {P : Type u} {L : Type v} {Λ : Type w}
    [Finite P] [Finite L] [Finite Λ] : Finite (MPoint P L Λ) :=
  Finite.of_equiv _ (equivSum P L Λ).symm

end MPoint

/-- Line carrier `Z = { z_{p, λ} | p ∈ P, λ ∈ Λ }` of Construction `M(Γ, φ)`. -/
@[ext]
structure MLine {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (Λ : Type w) : Type (max u w) where
  /-- Base point index in `P`. -/
  point : P
  /-- Label index in `Λ`. -/
  label : Λ

namespace MLine

/-- Canonical equivalence between `MLine φ Λ` and `P × Λ`. -/
def equivProd {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (Λ : Type w) :
    MLine φ Λ ≃ P × Λ where
  toFun l := (l.point, l.label)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `MLine φ Λ`. -/
instance instDecidableEq {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (Λ : Type w) [DecidableEq P] [DecidableEq Λ] :
    DecidableEq (MLine φ Λ) :=
  (equivProd φ Λ).decidableEq

/-- `Finite` instance on `MLine φ Λ`. -/
instance instFinite {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (Λ : Type w) [Finite P] [Finite Λ] :
    Finite (MLine φ Λ) :=
  Finite.of_equiv _ (equivProd φ Λ).symm

end MLine

/-- Incidence relation of Construction `M(Γ, φ)`: `x_p I' z_{q, λ}` iff `p = q`, and
`y_{b, λ} I' z_{p, μ}` iff `p ∈ b` and `φ(bp) • λ = μ`. -/
def mMem {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    {φ : FreeGroup (IncidenceEdge P L) →* G}
    (l : MLine φ Λ) : MPoint P L Λ → Prop
  | .x p => p = l.point
  | .y b lam => ∃ h : l.point ∈ b, φ (FreeGroup.of ⟨(b, l.point), h⟩) • lam = l.label

/-- `Membership` instance on `(MPoint P L Λ, MLine φ Λ)` for Construction `M(Γ, φ)`. -/
instance instMembershipMLine {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    {φ : FreeGroup (IncidenceEdge P L) →* G} :
    Membership (MPoint P L Λ) (MLine φ Λ) :=
  ⟨mMem⟩

/-- Incidence of a point-type point `x_p` with line `⟨q, mu⟩` holds iff `p = q`. -/
@[simp] lemma x_mem_mk_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    {φ : FreeGroup (IncidenceEdge P L) →* G} {p q : P} {mu : Λ} :
    (MPoint.x p : MPoint P L Λ) ∈ (⟨q, mu⟩ : MLine φ Λ) ↔ p = q := Iff.rfl

/-- Incidence of a line-type point `y_{b, λ}` with line `⟨p, mu⟩` holds iff `p ∈ b` and
`φ(bp) • λ = μ`. -/
@[simp] lemma y_mem_mk_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    {φ : FreeGroup (IncidenceEdge P L) →* G} {b : L} {lam : Λ} {p : P} {mu : Λ} :
    (MPoint.y b lam : MPoint P L Λ) ∈ (⟨p, mu⟩ : MLine φ Λ) ↔
      ∃ h : p ∈ b, φ (FreeGroup.of ⟨(b, p), h⟩) • lam = mu := Iff.rfl

/-- Given `h : p ∈ b`, `y_{b, λ}` is incident with `⟨p, mu⟩` iff `φ(bp) • λ = μ`. -/
lemma y_mem_mk_iff_of_mem {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    {φ : FreeGroup (IncidenceEdge P L) →* G} {b : L} {p : P} (h : p ∈ b) {lam mu : Λ} :
    (MPoint.y b lam : MPoint P L Λ) ∈ (⟨p, mu⟩ : MLine φ Λ) ↔
      φ (FreeGroup.of ⟨(b, p), h⟩) • lam = mu :=
  ⟨fun ⟨_, hsm⟩ ↦ hsm, fun hsm ↦ ⟨h, hsm⟩⟩

/-- Every Construction `M(Γ, φ)` over an incidence structure and nonempty `Λ` is itself an
`IsIncidenceStructure`. -/
instance instIsIncidenceStructureM {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    {φ : FreeGroup (IncidenceEdge P L) →* G} [hI : IsIncidenceStructure P L] [Nonempty Λ] :
    IsIncidenceStructure (MPoint P L Λ) (MLine φ Λ) where
  nonempty_points := let ⟨p⟩ := hI.nonempty_points; ⟨.x p⟩
  nonempty_lines := let ⟨p⟩ := hI.nonempty_points; let ⟨lam⟩ := ‹Nonempty Λ›; ⟨⟨p, lam⟩⟩
  exists_mem := by
    obtain ⟨p⟩ := hI.nonempty_points
    obtain ⟨lam⟩ := ‹Nonempty Λ›
    exact ⟨.x p, ⟨p, lam⟩, rfl⟩

/-! ### Proposition: Switching induces an isomorphism of M(Γ, φ) and M(Γ, ^f φ) -/

/-- Potential switching `f : P ⊕ L → G` induces an incidence isomorphism between `M(Γ, φ)` and
`M(Γ, ^f φ)`. -/
def switchingIso {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (f : P ⊕ L → G) :
    Configuration.Iso (MPoint P L Λ) (MLine φ Λ)
      (MPoint P L Λ) (MLine (switchGainFun φ f) Λ) where
  pointEquiv :=
    { toFun := fun
        | .x p => .x p
        | .y b lam => .y b (f (.inr b) • lam)
      invFun := fun
        | .x p => .x p
        | .y b lam => .y b ((f (.inr b))⁻¹ • lam)
      left_inv := fun
        | .x _ => rfl
        | .y b lam => by simp
      right_inv := fun
        | .x _ => rfl
        | .y b lam => by simp }
  lineEquiv :=
    { toFun := fun l ↦ ⟨l.point, f (.inl l.point) • l.label⟩
      invFun := fun l ↦ ⟨l.point, (f (.inl l.point))⁻¹ • l.label⟩
      left_inv := fun l ↦ by cases l; simp
      right_inv := fun l ↦ by cases l; simp }
  mem_iff' {u l} := by
    rcases l with ⟨p, mu⟩
    rcases u with q | ⟨b, lam⟩
    · simp
    · change (∃ h : p ∈ b,
          switchGainFun φ f (FreeGroup.of ⟨(b, p), h⟩) • (f (.inr b) • lam) =
            f (.inl p) • mu) ↔
        ∃ h : p ∈ b, φ (FreeGroup.of ⟨(b, p), h⟩) • lam = mu
      refine exists_congr fun _ ↦ ?_
      simp only [switchGainFun_apply_of]
      rw [mul_assoc, mul_smul, mul_smul, inv_smul_smul,
        smul_left_cancel_iff (f (.inl p))]

/-- Action of `switchingIso φ f` on point-type points `x_p`. -/
@[simp] lemma switchingIso_pointEquiv_x {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (f : P ⊕ L → G) (p : P) :
    (switchingIso (Λ := Λ) φ f).pointEquiv (.x p) = .x p := rfl

/-- Action of `switchingIso φ f` on line-type points `y_{b, λ}`. -/
@[simp] lemma switchingIso_pointEquiv_y {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (f : P ⊕ L → G) (b : L) (lam : Λ) :
    (switchingIso (Λ := Λ) φ f).pointEquiv (.y b lam) = .y b (f (.inr b) • lam) := rfl

/-- Action of `switchingIso φ f` on lines `⟨p, λ⟩`. -/
@[simp] lemma switchingIso_lineEquiv {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (f : P ⊕ L → G) (p : P) (lam : Λ) :
    (switchingIso (Λ := Λ) φ f).lineEquiv ⟨p, lam⟩ = ⟨p, f (.inl p) • lam⟩ := rfl

/-- Switching preserves `IsWeakGeneralizedPolygon` for `M(Γ, φ)`. -/
theorem switchingIso_isWeakGeneralizedPolygon_iff {P : Type u} {L : Type v} {G : Type z}
    {Λ : Type w} [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (f : P ⊕ L → G) (n : ℕ) :
    IsWeakGeneralizedPolygon (MPoint P L Λ) (MLine φ Λ) n ↔
      IsWeakGeneralizedPolygon (MPoint P L Λ) (MLine (switchGainFun φ f) Λ) n :=
  Iso.isWeakGeneralizedPolygon_iff (switchingIso (Λ := Λ) φ f)

/-! ### Proposition: Chains of line-type points and lines in M(Γ, φ) -/

/-- Lift a vertex `u : P ⊕ L` with label `λ : Λ` to the line-type point `y_{b, λ}` (for a line
`b`) or line `z_{p, λ}` (for a point `p`) in `M(Γ, φ)`. -/
def liftVertex {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (Λ : Type w) :
    P ⊕ L → Λ → MPoint P L Λ ⊕ MLine φ Λ
  | .inl p, lam => .inr ⟨p, lam⟩
  | .inr b, lam => .inl (.y b lam)

/-- Evaluation of `liftVertex` on a point `.inl p`. -/
@[simp] lemma liftVertex_inl {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (Λ : Type w) (p : P) (lam : Λ) :
    liftVertex φ Λ (.inl p) lam = .inr ⟨p, lam⟩ := rfl

/-- Evaluation of `liftVertex` on a line `.inr b`. -/
@[simp] lemma liftVertex_inr {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (Λ : Type w) (b : L) (lam : Λ) :
    liftVertex φ Λ (.inr b) lam = .inl (.y b lam) := rfl

private lemma walkGain_cons {P : Type u} {L : Type v} {G : Type z} [Membership P L] [Group G]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {u x v : P ⊕ L}
    (h : (Configuration.leviGraph P L).Adj u x) (w : (Configuration.leviGraph P L).Walk x v) :
    walkGain φ (.cons h w) = walkGain φ w * walkGain φ (.cons h .nil) :=
  walkGain_append φ (.cons h .nil) w

/-- Single-step adjacency between lifted vertices in `M(Γ, φ)` holds if and only if the base
vertices are adjacent in `leviGraph P L` and the labels evolve by the edge gain. -/
lemma adj_liftVertex_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {u₁ u₂ : P ⊕ L} {lam₁ lam₂ : Λ} :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj
        (liftVertex φ Λ u₁ lam₁) (liftVertex φ Λ u₂ lam₂) ↔
      ∃ hadj : (Configuration.leviGraph P L).Adj u₁ u₂,
        lam₂ = walkGain φ (.cons hadj .nil) • lam₁ := by
  rcases u₁ with p₁ | b₁ <;> rcases u₂ with p₂ | b₂
  · simp
  · rw [liftVertex_inl, liftVertex_inr, Configuration.leviGraph_adj_inr_inl, y_mem_mk_iff]
    constructor
    · rintro ⟨hmem, hsm⟩
      have hadj : (Configuration.leviGraph P L).Adj (.inl p₁) (.inr b₂) := hmem
      refine ⟨hadj, ?_⟩
      simp [walkGain_cons_inl_inr, ← hsm, inv_smul_smul]
    · rintro ⟨hadj, hlam⟩
      have hmem : p₁ ∈ b₂ := hadj
      refine ⟨hmem, ?_⟩
      simp only [walkGain_cons_inl_inr, walkGain_nil, one_mul] at hlam
      rw [hlam, smul_inv_smul]
  · rw [liftVertex_inr, liftVertex_inl, Configuration.leviGraph_adj_inl_inr, y_mem_mk_iff]
    constructor
    · rintro ⟨hmem, hsm⟩
      have hadj : (Configuration.leviGraph P L).Adj (.inr b₁) (.inl p₂) := hmem
      refine ⟨hadj, ?_⟩
      simp [walkGain_cons_inr_inl, hsm]
    · rintro ⟨hadj, hlam⟩
      have hmem : p₂ ∈ b₁ := hadj
      refine ⟨hmem, ?_⟩
      simpa [walkGain_cons_inr_inl] using hlam.symm
  · simp

/-- Lift a walk `w` in `leviGraph P L` starting from label `λ₀` to a walk of equal length in
`leviGraph (MPoint P L Λ) (MLine φ Λ)` ending at label `walkGain φ w • λ₀`. -/
def liftWalk {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    ∀ {u v : P ⊕ L} (w : (Configuration.leviGraph P L).Walk u v) (lam₀ : Λ),
      (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
        (liftVertex φ Λ u lam₀) (liftVertex φ Λ v (walkGain φ w • lam₀))
  | _, _, .nil, lam₀ =>
    SimpleGraph.Walk.nil.copy rfl (by simp)
  | u, _, .cons (v := x) hadj rest, lam₀ =>
    let step : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj
        (liftVertex φ Λ u lam₀) (liftVertex φ Λ x (walkGain φ (.cons hadj .nil) • lam₀)) :=
      (adj_liftVertex_iff φ).mpr ⟨hadj, rfl⟩
    let tail := liftWalk φ rest (walkGain φ (.cons hadj .nil) • lam₀)
    (SimpleGraph.Walk.cons step tail).copy rfl (by
      rw [← mul_smul, ← walkGain_cons])
termination_by _ _ w _ => w.length

/-- `liftWalk` preserves walk length. -/
@[simp] lemma liftWalk_length {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    {u v : P ⊕ L} (w : (Configuration.leviGraph P L).Walk u v) (lam₀ : Λ) :
    (liftWalk φ w lam₀).length = w.length := by
  induction w generalizing lam₀ with
  | nil =>
    rw [liftWalk]
    simp
  | cons hadj rest ih =>
    rw [liftWalk]
    simp [ih]

/-- A `k`-chain in a configuration `(P, L)` is a sequence `(u₀, ..., u_k)` of length `k + 1` in
`P ⊕ L` whose consecutive terms are adjacent in `leviGraph P L`. -/
def IsChain {P : Type u} {L : Type v} [Membership P L] {k : ℕ} (u : Fin (k + 1) → P ⊕ L) : Prop :=
  ∀ i : Fin k, (Configuration.leviGraph P L).Adj (u i.castSucc) (u i.succ)

/-- Explicit characterization of `IsChain`. -/
lemma isChain_iff {P : Type u} {L : Type v} [Membership P L] {k : ℕ}
    (u : Fin (k + 1) → P ⊕ L) :
    IsChain u ↔ ∀ i : Fin k, (Configuration.leviGraph P L).Adj (u i.castSucc) (u i.succ) :=
  Iff.rfl

/-- The first adjacency in a chain of length at least `1`. -/
lemma IsChain.adj_zero {P : Type u} {L : Type v} [Membership P L] {k : ℕ}
    {u : Fin (k + 2) → P ⊕ L} (hu : IsChain u) :
    (Configuration.leviGraph P L).Adj (u 0) (u (Fin.succ 0)) :=
  hu 0

/-- The tail of a chain of length at least `1` is a chain. -/
lemma IsChain.tail {P : Type u} {L : Type v} [Membership P L] {k : ℕ}
    {u : Fin (k + 2) → P ⊕ L} (hu : IsChain u) :
    IsChain (fun i ↦ u i.succ) :=
  fun i ↦ hu i.succ

/-- Convert an `IsChain u` on `Fin (k + 1)` into a `SimpleGraph.Walk` from `u 0` to `u ⟨k, _⟩`. -/
def walkOfChain {P : Type u} {L : Type v} [Membership P L] :
    ∀ {k : ℕ} (u : Fin (k + 1) → P ⊕ L), IsChain u →
      (Configuration.leviGraph P L).Walk (u 0) (u (Fin.last k))
  | 0, _, _ => .nil
  | _ + 1, u, hu =>
    .cons (IsChain.adj_zero hu) (walkOfChain (fun i ↦ u i.succ) (IsChain.tail hu))

/-- Length of `walkOfChain u hu` equals `k`. -/
@[simp] lemma walkOfChain_length {P : Type u} {L : Type v} [Membership P L] :
    ∀ {k : ℕ} (u : Fin (k + 1) → P ⊕ L) (hu : IsChain u), (walkOfChain u hu).length = k
  | 0, _, _ => rfl
  | _ + 1, u, hu => by
    rw [walkOfChain, SimpleGraph.Walk.length_cons, walkOfChain_length]

private lemma walkGain_single_cast {P : Type u} {L : Type v} {G : Type z}
    [Membership P L] [Group G] (φ : FreeGroup (IncidenceEdge P L) →* G)
    {u₁ u₂ v : P ⊕ L} (e : u₁ = u₂)
    (h₁ : (Configuration.leviGraph P L).Adj u₁ v)
    (h₂ : (Configuration.leviGraph P L).Adj u₂ v) :
    walkGain φ (.cons h₁ .nil) = walkGain φ (.cons h₂ .nil) := by
  subst e; rfl

/-- Lifting a chain step-by-step from `λ₀` along `u` produces an explicit label family `λ` whose
final value is `walkGain φ (walkOfChain u hu) • λ₀`. -/
def liftChainLabels {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    ∀ {k : ℕ} (u : Fin (k + 1) → P ⊕ L), IsChain u → Λ → Fin (k + 1) → Λ
  | 0, _, _, lam₀, _ => lam₀
  | _ + 1, u, hu, lam₀, i =>
    Fin.cases lam₀
      (liftChainLabels φ (fun j ↦ u j.succ) (IsChain.tail hu)
        (walkGain φ (.cons (IsChain.adj_zero hu) .nil) • lam₀)) i

@[simp] private lemma liftChainLabels_zero {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    ∀ {k : ℕ} (u : Fin (k + 1) → P ⊕ L) (hu : IsChain u) (lam₀ : Λ),
      liftChainLabels φ u hu lam₀ 0 = lam₀
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

private lemma liftChainLabels_castSucc_zero {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {k : ℕ}
    (u : Fin (k + 2) → P ⊕ L) (hu : IsChain u) (lam₀ : Λ) :
    liftChainLabels φ u hu lam₀ (Fin.castSucc 0) = lam₀ := by
  rw [Fin.castSucc_zero, liftChainLabels_zero]

@[simp] private lemma liftChainLabels_succ {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {k : ℕ}
    (u : Fin (k + 2) → P ⊕ L) (hu : IsChain u) (lam₀ : Λ) (i : Fin (k + 1)) :
    liftChainLabels φ u hu lam₀ i.succ =
      liftChainLabels φ (fun j ↦ u j.succ) (IsChain.tail hu)
        (walkGain φ (.cons (IsChain.adj_zero hu) .nil) • lam₀) i := rfl

/-- `liftChainLabels` gives a valid chain in `M(Γ, φ)` whose final label is `walkGain • λ₀`. -/
lemma isChain_liftChainLabels {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    ∀ {k : ℕ} (u : Fin (k + 1) → P ⊕ L) (hu : IsChain u) (lam₀ : Λ),
      IsChain (fun i ↦ liftVertex φ Λ (u i) (liftChainLabels φ u hu lam₀ i)) ∧
        liftChainLabels φ u hu lam₀ (Fin.last k) = walkGain φ (walkOfChain u hu) • lam₀
  | 0, u, hu, lam₀ => by
    refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
    simp [liftChainLabels, walkOfChain]
  | k + 1, u, hu, lam₀ => by
    obtain ⟨ih_chain, ih_last⟩ :=
      isChain_liftChainLabels φ (fun j ↦ u j.succ) (IsChain.tail hu)
        (walkGain φ (.cons (IsChain.adj_zero hu) .nil) • lam₀)
    constructor
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · refine (adj_liftVertex_iff φ).mpr ⟨hu 0, ?_⟩
        rw [liftChainLabels_castSucc_zero, liftChainLabels_succ, liftChainLabels_zero,
          walkGain_single_cast φ (congrArg u Fin.castSucc_zero) (IsChain.adj_zero hu)]
      · rw [← Fin.succ_castSucc]
        dsimp only
        rw [liftChainLabels_succ, liftChainLabels_succ]
        exact ih_chain j
    · change liftChainLabels φ u hu lam₀ (Fin.succ (Fin.last k)) =
        walkGain φ (walkOfChain u hu) • lam₀
      rw [liftChainLabels_succ, ih_last, ← mul_smul, walkOfChain, ← walkGain_cons]

/-- Any chain of lifted vertices `(liftVertex φ Λ (u i) (lam i))` in `M(Γ, φ)` projects to a
chain `u` in `(P, L)` with final label `walkGain φ (walkOfChain u hu) • lam 0`. -/
lemma chain_lift_label_eq {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    ∀ {k : ℕ} (u : Fin (k + 1) → P ⊕ L) (lam : Fin (k + 1) → Λ),
      IsChain (fun i ↦ liftVertex φ Λ (u i) (lam i)) →
      ∃ hu : IsChain u, lam (Fin.last k) = walkGain φ (walkOfChain u hu) • lam 0
  | 0, u, lam, _ => ⟨fun i ↦ Fin.elim0 i, by simp [walkOfChain]⟩
  | k + 1, u, lam, hm => by
    have hstep : ∃ hadj : (Configuration.leviGraph P L).Adj (u 0) (u (Fin.succ 0)),
        lam (Fin.succ 0) = walkGain φ (.cons hadj .nil) • lam 0 := by
      have hm0 := (adj_liftVertex_iff φ).mp (hm 0)
      rw [Fin.castSucc_zero] at hm0
      exact hm0
    obtain ⟨hadj0, hlam1⟩ := hstep
    obtain ⟨hu_tail, hlam_last⟩ :=
      chain_lift_label_eq φ (fun i ↦ u i.succ) (fun i ↦ lam i.succ) (fun i ↦ hm i.succ)
    have hu : IsChain u := fun i ↦
      Fin.cases (by rw [Fin.castSucc_zero]; exact hadj0) (fun j ↦ hu_tail j) i
    refine ⟨hu, ?_⟩
    change lam (Fin.succ (Fin.last k)) = _
    rw [hlam_last, hlam1, ← mul_smul, walkOfChain, ← walkGain_cons]

/-- A sequence `(u₀, ..., u_k)` (`k : ℕ`) is a `k`-chain in `(P, L)` if and only if there exist
labels `λ_i ∈ Λ` making `(liftVertex (u_i, λ_i))` a `k`-chain in `M(Γ, φ)`. -/
theorem chain_lift_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {k : ℕ} (u : Fin (k + 1) → P ⊕ L) :
    IsChain u ↔ ∃ lam : Fin (k + 1) → Λ, IsChain (fun i ↦ liftVertex φ Λ (u i) (lam i)) := by
  constructor
  · intro hu
    obtain ⟨lam₀⟩ := ‹Nonempty Λ›
    exact ⟨liftChainLabels φ u hu lam₀, (isChain_liftChainLabels φ u hu lam₀).1⟩
  · rintro ⟨lam, hm⟩
    exact (chain_lift_label_eq φ u lam hm).1

/-! ### The Rho Function -/

section Rho

variable {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
  [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]

/-- Given a linear space `(P, L)`, line `b : L`, non-incident point `p ∉ b`, and `q ∈ b`, the
`3`-step walk `(b, q, b', p)` where `b'` is the unique line through `p` and `q`. -/
noncomputable def rhoWalk (b : L) {p : P} (hp : p ∉ b) (q : {q : P // q ∈ b}) :
    (Configuration.leviGraph P L).Walk (.inr b) (.inl p) :=
  have hpq : p ≠ q.1 := fun h ↦ hp (h ▸ q.2)
  .cons (Configuration.leviGraph_adj_inr_inl.mpr q.2)
    (.cons (Configuration.leviGraph_adj_inl_inr.mpr
        (IsLinearSpace.mem_lineThrough_right (L := L) hpq))
      (.cons (Configuration.leviGraph_adj_inr_inl.mpr
        (IsLinearSpace.mem_lineThrough_left (L := L) hpq)) .nil))

/-- The gain function `ρ_{b,p} : P_b → G` attached to `b ∈ L` and `p ∉ b`. -/
noncomputable def rho (φ : FreeGroup (IncidenceEdge P L) →* G)
    (b : L) (p : P) (hp : p ∉ b) (q : {q : P // q ∈ b}) : G :=
  walkGain φ (rhoWalk b hp q)

/-- Definitional unfolding of `rho`. -/
lemma rho_def (φ : FreeGroup (IncidenceEdge P L) →* G) (b : L) (p : P) (hp : p ∉ b)
    (q : {q : P // q ∈ b}) :
    rho φ b p hp q = walkGain φ (rhoWalk b hp q) := rfl

/-- Explicit `3`-edge product formula for `rho φ b p hp q` using any line `b'` through `p` and
`q.1`. -/
lemma rho_eq (φ : FreeGroup (IncidenceEdge P L) →* G) (b : L) (p : P) (hp : p ∉ b)
    (q : {q : P // q ∈ b}) {b' : L} (hp' : p ∈ b') (hq' : q.1 ∈ b') :
    rho φ b p hp q =
      φ (FreeGroup.of ⟨(b', p), hp'⟩) * (φ (FreeGroup.of ⟨(b', q.1), hq'⟩))⁻¹ *
        φ (FreeGroup.of ⟨(b, q.1), q.2⟩) := by
  have hpq : p ≠ q.1 := fun h ↦ hp (h ▸ q.2)
  have hb' : b' = IsLinearSpace.lineThrough (L := L) hpq :=
    IsLinearSpace.lineThrough_eq hpq hp' hq'
  subst hb'
  simp [rho_def, rhoWalk, mul_assoc]

/-- The induced action map `ρ_{b,p,λ} : P_b → Λ` defined by `q ↦ ρ_{b,p}(q) • λ`. -/
noncomputable def rhoAct (φ : FreeGroup (IncidenceEdge P L) →* G)
    (b : L) (p : P) (hp : p ∉ b) (lam : Λ) (q : {q : P // q ∈ b}) : Λ :=
  rho φ b p hp q • lam

/-- Evaluation of `rhoAct`. -/
@[simp] lemma rhoAct_apply (φ : FreeGroup (IncidenceEdge P L) →* G)
    (b : L) (p : P) (hp : p ∉ b) (lam : Λ) (q : {q : P // q ∈ b}) :
    rhoAct φ b p hp lam q = rho φ b p hp q • lam := rfl

end Rho

end Papers.arxiv_2502_01805

end
