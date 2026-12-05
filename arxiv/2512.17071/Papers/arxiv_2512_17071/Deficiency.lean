module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2512_17071.FiniteCirculations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Box Coordinates, Copy Decomposition, and the Deficiency Lemma

Formalizes Section 3.3.1–3.3.2 (`subsec:construction`, `subsubsec:ingredients`, and boundary
size estimates in `subsubsec:surgery_and_extension`) of Kun–Tóth (`arXiv:2512.17071`):
1. Box coordinate grids `boxCoords` / `BoxCoord`, vertex sets `BoxVert`, and lifted graphs
   `boxGraph` (`V_0`, `E_0`), plus the `s^|ι|` disjoint isomorphic copy decomposition into
   `boxCopyGraph` (`\underline{V}_0`, `\underline{E}_0`).
2. Cube partition `inCube` / `cubeFinset` (`V_m`), tight coordinates `IsTightCoord`,
   `tightCount`, `interiorBox`, `oneTightBox`, and multi-tight boundary `geTwoTightVerts` (`V_0^+`).
3. Interior local isomorphism (`interiorNeighborEquiv`) and single-tight boundary lift
   characterizations (`boxGraph_lift_iff_of_oneTight_zero`, `boxGraph_lift_iff_of_oneTight_top`).
4. Lifted circulations `alphaLift`, deficiency (`vertexDeficiency`, `setDeficiency`,
   `boxDeficiency`), interior vanishing, copy invariance, the Deficiency Lemma
   (`deficiency_eq_zero_of_oneTight`), vanishing on `geTwoTightVerts`, and boundary cardinality
   bounds (`card_oneTightVerts_le`, `card_geTwoTightVerts_le`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section BoxCoordinates

/-- Discrete box coordinate grid `[K * M_n]_{scale} ⊆ ℚ`. -/
def boxCoords (K M_n scale : ℕ) : Finset ℚ := ratGrid (K * M_n) scale

lemma boxCoords_def (K M_n scale : ℕ) :
    boxCoords K M_n scale = ratGrid (K * M_n) scale := by rfl

lemma mem_boxCoords_iff {K M_n scale : ℕ} {q : ℚ} :
    q ∈ boxCoords K M_n scale ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ K * M_n * scale ∧ q = (m : ℚ) / (scale : ℚ) := by
  rw [boxCoords_def, mem_ratGrid_iff]

lemma boxCoords_card {K M_n scale : ℕ} (hscale : 0 < scale) :
    (boxCoords K M_n scale).card = K * M_n * scale := by
  rw [boxCoords_def, ratGrid_card hscale]

lemma boxCoords_pos {K M_n scale : ℕ} (hscale : 0 < scale) {q : ℚ}
    (hq : q ∈ boxCoords K M_n scale) : 0 < q := ratGrid_pos hscale hq

lemma boxCoords_le {K M_n scale : ℕ} (hscale : 0 < scale) {q : ℚ}
    (hq : q ∈ boxCoords K M_n scale) : q ≤ (K * M_n : ℕ) := by
  simpa only [Nat.cast_mul] using ratGrid_le hscale hq

lemma scale_pos_of_mem_boxCoords {K M_n scale : ℕ} {q : ℚ}
    (hq : q ∈ boxCoords K M_n scale) : 0 < scale := by
  rcases mem_boxCoords_iff.mp hq with ⟨_, hm1, hm2, _⟩
  by_contra h0
  have hs0 : scale = 0 := Nat.eq_zero_of_not_pos h0
  rw [hs0, mul_zero] at hm2; omega

private lemma intDiv_eq_mul_div {D_n s : ℕ} (hD : 0 < D_n) (hs : 0 < s) (z : ℤ) :
    (z : ℚ) / (D_n : ℚ) = ((z * (s : ℤ) : ℤ) : ℚ) / ((D_n * s : ℕ) : ℚ) := by
  push_cast; field_simp [Nat.cast_ne_zero.mpr hD.ne', Nat.cast_ne_zero.mpr hs.ne']

lemma boxCoords_add_intDiv_mem_iff {K M_n scale D_n : ℕ} (hscale : 0 < scale) (hD : 0 < D_n)
    (hdvd : D_n ∣ scale) {q : ℚ} (hq : q ∈ boxCoords K M_n scale) (z : ℤ) :
    q + (z : ℚ) / (D_n : ℚ) ∈ boxCoords K M_n scale ↔
      0 < q + (z : ℚ) / (D_n : ℚ) ∧ q + (z : ℚ) / (D_n : ℚ) ≤ (K * M_n : ℕ) := by
  refine ⟨fun h ↦ ⟨boxCoords_pos hscale h, boxCoords_le hscale h⟩, fun ⟨hpos, hle⟩ ↦ ?_⟩
  rcases mem_boxCoords_iff.mp hq with ⟨a, _, _, rfl⟩
  rcases hdvd with ⟨s, rfl⟩
  have hs : 0 < s := Nat.pos_of_mul_pos_left hscale
  have heq : (a : ℚ) / ((D_n * s : ℕ) : ℚ) + (z : ℚ) / (D_n : ℚ) =
      (((a : ℤ) + z * (s : ℤ) : ℤ) : ℚ) / ((D_n * s : ℕ) : ℚ) := by
    rw [intDiv_eq_mul_div hD hs z, ← add_div]; push_cast; ring
  rw [heq] at hpos hle
  have hsc_pos : (0 : ℚ) < ((D_n * s : ℕ) : ℚ) := Nat.cast_pos.mpr hscale
  have hz_pos : (0 : ℤ) < (a : ℤ) + z * (s : ℤ) :=
    by exact_mod_cast (div_pos_iff_of_pos_right hsc_pos).mp hpos
  have hz_le : (a : ℤ) + z * (s : ℤ) ≤ ((K * M_n * (D_n * s) : ℕ) : ℤ) :=
    by exact_mod_cast (div_le_iff₀ hsc_pos).mp hle
  refine mem_boxCoords_iff.mpr ⟨((a : ℤ) + z * (s : ℤ)).toNat, by omega, by omega, ?_⟩
  rw [heq]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hz_pos.le).symm

/-- Subtype of rational coordinates in `[K * M_n]_{scale}`. -/
abbrev BoxCoord (K M_n scale : ℕ) := {q : ℚ // q ∈ boxCoords K M_n scale}

@[ext] lemma BoxCoord.ext {K M_n scale : ℕ} {a b : BoxCoord K M_n scale} (h : a.1 = b.1) :
    a = b := Subtype.ext h

lemma card_boxCoord {K M_n scale : ℕ} (hscale : 0 < scale) :
    Fintype.card (BoxCoord K M_n scale) = K * M_n * scale := by
  rw [Fintype.card_coe, boxCoords_card hscale]

/-- Integer numerator `m ∈ {1, ..., K * M_n * scale}` of a box coordinate `m / scale`. -/
def boxCoordNat {K M_n scale : ℕ} (q : BoxCoord K M_n scale) : ℕ :=
  (q.1 * (scale : ℚ)).num.toNat

lemma boxCoordNat_def {K M_n scale : ℕ} (q : BoxCoord K M_n scale) :
    boxCoordNat q = (q.1 * (scale : ℚ)).num.toNat := by rfl

private lemma boxCoordNat_mk {K M_n scale : ℕ} (hscale : 0 < scale) {a : ℕ}
    (ha : ((a : ℚ) / (scale : ℚ)) ∈ boxCoords K M_n scale) :
    boxCoordNat ⟨(a : ℚ) / (scale : ℚ), ha⟩ = a := by
  rw [boxCoordNat_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hscale.ne'), Rat.num_natCast,
    Int.toNat_natCast]

private lemma boxCoordNat_spec {K M_n scale : ℕ} (q : BoxCoord K M_n scale) :
    1 ≤ boxCoordNat q ∧ boxCoordNat q ≤ K * M_n * scale ∧
      q.1 = (boxCoordNat q : ℚ) / (scale : ℚ) := by
  have hscale : 0 < scale := scale_pos_of_mem_boxCoords q.2
  rcases mem_boxCoords_iff.mp q.2 with ⟨m, hm1, hm2, hq⟩
  have hmul : q.1 * (scale : ℚ) = ((m : ℕ) : ℚ) := by
    rw [hq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hscale.ne')]
  have hnat : boxCoordNat q = m := by
    rw [boxCoordNat_def, hmul, Rat.num_natCast, Int.toNat_natCast]
  rw [hnat]; exact ⟨hm1, hm2, hq⟩

lemma boxCoordNat_pos {K M_n scale : ℕ} (q : BoxCoord K M_n scale) : 1 ≤ boxCoordNat q :=
  (boxCoordNat_spec q).1

lemma boxCoordNat_le {K M_n scale : ℕ} (q : BoxCoord K M_n scale) :
    boxCoordNat q ≤ K * M_n * scale := (boxCoordNat_spec q).2.1

lemma boxCoordNat_cast {K M_n scale : ℕ} (q : BoxCoord K M_n scale) :
    ((boxCoordNat q : ℚ) / (scale : ℚ)) = q.1 := (boxCoordNat_spec q).2.2.symm

lemma boxCoordNat_injective {K M_n scale : ℕ} :
    Function.Injective (boxCoordNat (K := K) (M_n := M_n) (scale := scale)) := fun a b hab ↦
  BoxCoord.ext (by rw [← boxCoordNat_cast a, ← boxCoordNat_cast b, hab])

/-- Vertex set `V_0 = V × ([K * M_n]_{scale})^ι` of the box graph. -/
abbrev BoxVert (V ι : Type*) (K M_n scale : ℕ) := V × (ι → BoxCoord K M_n scale)

lemma card_boxVert {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K M_n scale : ℕ} (hscale : 0 < scale) :
    Fintype.card (BoxVert V ι K M_n scale) =
      Fintype.card V * (K * M_n * scale) ^ Fintype.card ι := by
  rw [Fintype.card_prod, Fintype.card_fun, card_boxCoord hscale]

/-- Projection from `BoxVert` onto the base graph vertex set `V`. -/
def boxProj0 {V ι : Type*} {K M_n scale : ℕ} (x : BoxVert V ι K M_n scale) : V := x.1

lemma boxProj0_def {V ι : Type*} {K M_n scale : ℕ} (x : BoxVert V ι K M_n scale) :
    boxProj0 x = x.1 := by rfl

@[simp] lemma boxProj0_mk {V ι : Type*} {K M_n scale : ℕ} (u : V)
    (coords : ι → BoxCoord K M_n scale) :
    boxProj0 (K := K) (M_n := M_n) (scale := scale) (u, coords) = u := by rfl

/-- Projection from `BoxVert` onto the rational coordinate indexed by `b : ι`. -/
def boxProjCoord {V ι : Type*} {K M_n scale : ℕ} (b : ι)
    (x : BoxVert V ι K M_n scale) : ℚ := (x.2 b).1

lemma boxProjCoord_def {V ι : Type*} {K M_n scale : ℕ} (b : ι)
    (x : BoxVert V ι K M_n scale) : boxProjCoord b x = (x.2 b).1 := by rfl

@[simp] lemma boxProjCoord_mk {V ι : Type*} {K M_n scale : ℕ} (b : ι) (u : V)
    (coords : ι → BoxCoord K M_n scale) :
    boxProjCoord (K := K) (M_n := M_n) (scale := scale) b (u, coords) = (coords b).1 := by rfl

/-- The lifted box graph `(V_0, E_0)` over `G` with coordinate increments given by `β`. -/
def boxGraph {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (K M_n scale : ℕ) : SimpleGraph (BoxVert V ι K M_n scale) where
  Adj x y := G.Adj x.1 y.1 ∧ ∀ b : ι, (y.2 b).1 - (x.2 b).1 = β b (x.1, y.1)
  symm := ⟨fun ⟨u, _⟩ ⟨v, _⟩ ⟨huv, hdiff⟩ ↦ ⟨huv.symm, fun b ↦ by
    rw [hβ b u v huv, ← hdiff b]; ring⟩⟩
  loopless := ⟨fun ⟨u, _⟩ ⟨huu, _⟩ ↦ G.loopless.irrefl u huu⟩

@[simp] lemma boxGraph_adj {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale : ℕ} {x y : BoxVert V ι K M_n scale} :
    (boxGraph G β hβ K M_n scale).Adj x y ↔
      G.Adj x.1 y.1 ∧ ∀ b : ι, (y.2 b).1 - (x.2 b).1 = β b (x.1, y.1) := by rfl

/-- Graph homomorphism `V_0 → G` projecting onto the base vertex. -/
def boxProj0Hom {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (K M_n scale : ℕ) : boxGraph G β hβ K M_n scale →g G where
  toFun := boxProj0
  map_rel' h := h.1

@[simp] lemma boxProj0Hom_apply {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (K M_n scale : ℕ) (x : BoxVert V ι K M_n scale) :
    boxProj0Hom G β hβ K M_n scale x = x.1 := by rfl

end BoxCoordinates

section CopyDecomposition

/-- Base subgraph `(\underline{V}_0, \underline{E}_0)` with `scale = D_n`. -/
def boxCopyGraph {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (K M_n D_n : ℕ) : SimpleGraph (BoxVert V ι K M_n D_n) := boxGraph G β hβ K M_n D_n

lemma boxCopyGraph_def {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (K M_n D_n : ℕ) :
    boxCopyGraph G β hβ K M_n D_n = boxGraph G β hβ K M_n D_n := by rfl

@[simp] lemma boxCopyGraph_adj {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n D_n : ℕ} {x y : BoxVert V ι K M_n D_n} :
    (boxCopyGraph G β hβ K M_n D_n).Adj x y ↔
      G.Adj x.1 y.1 ∧ ∀ b : ι, (y.2 b).1 - (x.2 b).1 = β b (x.1, y.1) := by rfl

/-- Disjoint union of `s^|ι|` copies of `boxCopyGraph`. -/
def boxCopyUnionGraph {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (K M_n s D_n : ℕ) : SimpleGraph ((ι → Fin s) × BoxVert V ι K M_n D_n) where
  Adj p q := p.1 = q.1 ∧ (boxCopyGraph G β hβ K M_n D_n).Adj p.2 q.2
  symm := ⟨fun _ _ ⟨hr, hadj⟩ ↦ ⟨hr.symm, hadj.symm⟩⟩
  loopless := ⟨fun p ⟨_, hadj⟩ ↦ (boxCopyGraph G β hβ K M_n D_n).loopless.irrefl p.2 hadj⟩

@[simp] lemma boxCopyUnionGraph_adj {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n s D_n : ℕ} {p q : (ι → Fin s) × BoxVert V ι K M_n D_n} :
    (boxCopyUnionGraph G β hβ K M_n s D_n).Adj p q ↔
      p.1 = q.1 ∧ (boxCopyGraph G β hβ K M_n D_n).Adj p.2 q.2 := by rfl

private lemma copyCoord_fwd_mem {K M_n s D_n : ℕ} (r : Fin s) (q : BoxCoord K M_n D_n) :
    ((((boxCoordNat q - 1) * s + r.1 + 1 : ℕ) : ℚ) / ((s * D_n : ℕ) : ℚ)) ∈
      boxCoords K M_n (s * D_n) := by
  have hm1 := boxCoordNat_pos q; have hm2 := boxCoordNat_le q; have hr := r.2
  have hmul : boxCoordNat q * s ≤ K * M_n * D_n * s := Nat.mul_le_mul_right s hm2
  have h1 : (boxCoordNat q - 1) * s + s = boxCoordNat q * s := by
    have : boxCoordNat q = (boxCoordNat q - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  have h2 : K * M_n * D_n * s = K * M_n * (s * D_n) := by ring
  exact mem_boxCoords_iff.mpr ⟨(boxCoordNat q - 1) * s + r.1 + 1, by omega, by omega, rfl⟩

private lemma copyCoord_inv_mem {K M_n s D_n : ℕ} (q : BoxCoord K M_n (s * D_n)) :
    ((((boxCoordNat q - 1) / s + 1 : ℕ) : ℚ) / (D_n : ℚ)) ∈ boxCoords K M_n D_n := by
  have ha1 := boxCoordNat_pos q; have ha2 := boxCoordNat_le q
  have hlt : boxCoordNat q - 1 < s * (K * M_n * D_n) := by
    have : K * M_n * (s * D_n) = s * (K * M_n * D_n) := by ring
    omega
  exact mem_boxCoords_iff.mpr
    ⟨(boxCoordNat q - 1) / s + 1, Nat.succ_pos _, Nat.div_lt_of_lt_mul hlt, rfl⟩

/-- Coordinate-level bijection `Fin s × BoxCoord K M_n D_n ≃ BoxCoord K M_n (s * D_n)`. -/
def copyCoordEquiv {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n) :
    Fin s × BoxCoord K M_n D_n ≃ BoxCoord K M_n (s * D_n) where
  toFun rq := ⟨_, copyCoord_fwd_mem rq.1 rq.2⟩
  invFun q := (⟨(boxCoordNat q - 1) % s, Nat.mod_lt _ hs⟩, ⟨_, copyCoord_inv_mem q⟩)
  left_inv := by
    rintro ⟨r, q⟩
    have hnat : boxCoordNat ⟨_, copyCoord_fwd_mem r q⟩ = (boxCoordNat q - 1) * s + r.1 + 1 :=
      boxCoordNat_mk (Nat.mul_pos hs hD) (copyCoord_fwd_mem r q)
    ext
    · change (boxCoordNat ⟨_, copyCoord_fwd_mem r q⟩ - 1) % s = r.1
      rw [hnat, Nat.add_sub_cancel, add_comm ((boxCoordNat q - 1) * s),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    · change ((((boxCoordNat ⟨_, copyCoord_fwd_mem r q⟩ - 1) / s + 1 : ℕ) : ℚ) / (D_n : ℚ)) = q.1
      rw [hnat, Nat.add_sub_cancel, add_comm _ r.1, mul_comm _ s, Nat.add_mul_div_left _ _ hs,
        Nat.div_eq_of_lt r.2, zero_add, Nat.sub_add_cancel (boxCoordNat_pos q), boxCoordNat_cast]
  right_inv q := by
    apply BoxCoord.ext
    have hnat : boxCoordNat ⟨_, copyCoord_inv_mem q⟩ = (boxCoordNat q - 1) / s + 1 :=
      boxCoordNat_mk hD (copyCoord_inv_mem q)
    change ((((boxCoordNat ⟨_, copyCoord_inv_mem q⟩ - 1) * s +
        (boxCoordNat q - 1) % s + 1 : ℕ) : ℚ) / ((s * D_n : ℕ) : ℚ)) = q.1
    have hdm := Nat.div_add_mod (boxCoordNat q - 1) s; rw [mul_comm] at hdm
    have hpos := boxCoordNat_pos q
    rw [hnat, Nat.add_sub_cancel, show (boxCoordNat q - 1) / s * s + (boxCoordNat q - 1) % s + 1 =
      boxCoordNat q by omega, boxCoordNat_cast]

lemma copyCoordEquiv_sub {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (r : Fin s) (q₁ q₂ : BoxCoord K M_n D_n) :
    (copyCoordEquiv hs hD (r, q₂)).1 - (copyCoordEquiv hs hD (r, q₁)).1 = q₂.1 - q₁.1 := by
  change ((((boxCoordNat q₂ - 1) * s + r.1 + 1 : ℕ) : ℚ) / ((s * D_n : ℕ) : ℚ)) -
      ((((boxCoordNat q₁ - 1) * s + r.1 + 1 : ℕ) : ℚ) / ((s * D_n : ℕ) : ℚ)) = q₂.1 - q₁.1
  rw [← boxCoordNat_cast q₂, ← boxCoordNat_cast q₁]
  push_cast; rw [Nat.cast_sub (boxCoordNat_pos q₁), Nat.cast_sub (boxCoordNat_pos q₂), Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr hs.ne', Nat.cast_ne_zero.mpr hD.ne']; ring

lemma copyCoordEquiv_eq_coset_of_sub_intDiv {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    {r₁ r₂ : Fin s} {q₁ q₂ : BoxCoord K M_n D_n} {z : ℤ}
    (hdiff : (copyCoordEquiv hs hD (r₂, q₂)).1 - (copyCoordEquiv hs hD (r₁, q₁)).1 =
      (z : ℚ) / (D_n : ℚ)) : r₁ = r₂ := by
  change ((((boxCoordNat q₂ - 1) * s + r₂.1 + 1 : ℕ) : ℚ) / ((s * D_n : ℕ) : ℚ)) -
      ((((boxCoordNat q₁ - 1) * s + r₁.1 + 1 : ℕ) : ℚ) / ((s * D_n : ℕ) : ℚ)) =
      (z : ℚ) / (D_n : ℚ) at hdiff
  have hd := congrArg (· * ((s : ℚ) * (D_n : ℚ))) hdiff
  push_cast at hd
  field_simp [Nat.cast_ne_zero.mpr hs.ne', Nat.cast_ne_zero.mpr hD.ne'] at hd
  have hmul : (((boxCoordNat q₂ - 1 : ℕ) : ℤ) * (s : ℤ) + (r₂.1 : ℤ) + 1) -
      (((boxCoordNat q₁ - 1 : ℕ) : ℤ) * (s : ℤ) + (r₁.1 : ℤ) + 1) = z * (s : ℤ) := by
    exact_mod_cast (by push_cast; linarith :
      ((((boxCoordNat q₂ - 1 : ℕ) : ℚ) * s + r₂.1 + 1) -
        (((boxCoordNat q₁ - 1 : ℕ) : ℚ) * s + r₁.1 + 1)) = (z * (s : ℤ) : ℚ))
  rcases (⟨z + ((boxCoordNat q₁ - 1 : ℕ) : ℤ) - ((boxCoordNat q₂ - 1 : ℕ) : ℤ),
    by linarith⟩ : (s : ℤ) ∣ ((r₂.1 : ℤ) - (r₁.1 : ℤ))) with ⟨k, hk⟩
  have hlt1 : (r₁.1 : ℤ) < s := Int.ofNat_lt.mpr r₁.2
  have hlt2 : (r₂.1 : ℤ) < s := Int.ofNat_lt.mpr r₂.2
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk; exact Fin.ext (by omega)

lemma copyCoordEquiv_gt_nat_iff {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (r : Fin s) (q : BoxCoord K M_n D_n) (k : ℕ) :
    (k : ℚ) < (copyCoordEquiv hs hD (r, q)).1 ↔ (k : ℚ) < q.1 := by
  have hsc_pos : (0 : ℚ) < ((s * D_n : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hs hD)
  change (k : ℚ) < ((((boxCoordNat q - 1) * s + r.1 + 1 : ℕ) : ℚ) / ((s * D_n : ℕ) : ℚ)) ↔
    (k : ℚ) < q.1
  rw [← boxCoordNat_cast q, lt_div_iff₀ hsc_pos, lt_div_iff₀ (Nat.cast_pos.mpr hD)]
  norm_cast; have hm1 := boxCoordNat_pos q; have hr := r.2
  have hmul : k * (s * D_n) = k * D_n * s := by ring
  refine ⟨fun h ↦ by
    by_contra hle
    have := Nat.mul_le_mul_right s (by omega : (boxCoordNat q - 1) + 1 ≤ k * D_n)
    linarith [show ((boxCoordNat q - 1) + 1) * s = (boxCoordNat q - 1) * s + s by ring], fun h ↦ ?_⟩
  have h1 := Nat.mul_le_mul_right s (by omega : k * D_n ≤ boxCoordNat q - 1); omega

lemma copyCoordEquiv_le_nat_iff {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (r : Fin s) (q : BoxCoord K M_n D_n) (k : ℕ) :
    (copyCoordEquiv hs hD (r, q)).1 ≤ (k : ℚ) ↔ q.1 ≤ (k : ℚ) := by
  simpa only [not_lt] using not_congr (copyCoordEquiv_gt_nat_iff hs hD r q k)

/-- Bijection decomposing `BoxVert V ι K M_n (s * D_n)` into `s^|ι|` copies of
`BoxVert V ι K M_n D_n`. -/
def copyEquiv {V ι : Type*} {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n) :
    (ι → Fin s) × BoxVert V ι K M_n D_n ≃ BoxVert V ι K M_n (s * D_n) where
  toFun p := (p.2.1, fun b ↦ copyCoordEquiv hs hD (p.1 b, p.2.2 b))
  invFun y :=
    (fun b ↦ ((copyCoordEquiv hs hD).symm (y.2 b)).1,
      (y.1, fun b ↦ ((copyCoordEquiv hs hD).symm (y.2 b)).2))
  left_inv := fun ⟨_, _, _⟩ ↦ by ext b <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by ext b <;> simp

@[simp] lemma copyEquiv_apply_fst {V ι : Type*} {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (p : (ι → Fin s) × BoxVert V ι K M_n D_n) : (copyEquiv hs hD p).1 = p.2.1 := by rfl

@[simp] lemma copyEquiv_apply_snd {V ι : Type*} {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (p : (ι → Fin s) × BoxVert V ι K M_n D_n) (b : ι) :
    ((copyEquiv hs hD p).2 b).1 = (copyCoordEquiv hs hD (p.1 b, p.2.2 b)).1 := by rfl

lemma copyEquiv_slice_adj_iff {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n) (r : ι → Fin s)
    (x y : BoxVert V ι K M_n D_n) :
    (boxGraph G β hβ K M_n (s * D_n)).Adj (copyEquiv hs hD (r, x)) (copyEquiv hs hD (r, y)) ↔
      (boxCopyGraph G β hβ K M_n D_n).Adj x y := by
  simp only [boxGraph_adj, boxCopyGraph_adj, copyEquiv_apply_fst, copyEquiv_apply_snd,
    copyCoordEquiv_sub]

/-- Graph isomorphism between the `s^|ι|`-fold disjoint union of `boxCopyGraph` and
`boxGraph G β hβ K M_n (s * D_n)`. -/
def copyIso {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) :
    boxCopyUnionGraph G β hβ K M_n s D_n ≃g boxGraph G β hβ K M_n (s * D_n) where
  toEquiv := copyEquiv hs hD
  map_rel_iff' := by
    rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    simp only [boxGraph_adj, boxCopyUnionGraph_adj, boxCopyGraph_adj, copyEquiv_apply_fst,
      copyEquiv_apply_snd]
    refine ⟨fun ⟨hadj, hdiff⟩ ↦ ?_, fun ⟨rfl, hadj, hdiff⟩ ↦
      ⟨hadj, fun b ↦ by simpa only [copyCoordEquiv_sub] using hdiff b⟩⟩
    have hr : r₁ = r₂ := funext fun b ↦ by
      rcases hβ_den b x₁.1 x₂.1 hadj with ⟨z, hz⟩
      have hb := hdiff b; rw [hz] at hb
      exact copyCoordEquiv_eq_coset_of_sub_intDiv hs hD hb
    subst hr
    exact ⟨rfl, hadj, fun b ↦ by simpa only [copyCoordEquiv_sub] using hdiff b⟩

@[simp] lemma copyIso_apply_fst {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (p : (ι → Fin s) × BoxVert V ι K M_n D_n) :
    boxProj0 (copyIso G β hβ (K := K) (M_n := M_n) hs hD hβ_den p) = boxProj0 p.2 := by rfl

end CopyDecomposition

section CubePartition

/-- Membership of `x` in the `M_n`-box `V_m` indexed by `m : ι → Fin K`. -/
def inCube {V ι : Type*} {K scale : ℕ} (M_n : ℕ) (m : ι → Fin K)
    (x : BoxVert V ι K M_n scale) : Prop :=
  ∀ b : ι, (((m b).1 * M_n : ℕ) : ℚ) < (x.2 b).1 ∧
    (x.2 b).1 ≤ ((((m b).1 + 1) * M_n : ℕ) : ℚ)

lemma inCube_def {V ι : Type*} {K scale : ℕ} (M_n : ℕ) (m : ι → Fin K)
    (x : BoxVert V ι K M_n scale) :
    inCube M_n m x =
      (∀ b : ι, (((m b).1 * M_n : ℕ) : ℚ) < (x.2 b).1 ∧
        (x.2 b).1 ≤ ((((m b).1 + 1) * M_n : ℕ) : ℚ)) := by rfl

lemma inCube_copyEquiv_iff {V ι : Type*} {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (m : ι → Fin K) (r : ι → Fin s) (x : BoxVert V ι K M_n D_n) :
    inCube M_n m (copyEquiv hs hD (r, x)) ↔ inCube M_n m x := by
  simp only [inCube_def, copyEquiv_apply_snd, copyCoordEquiv_gt_nat_iff,
    copyCoordEquiv_le_nat_iff]

lemma eq_of_inCube {V ι : Type*} {K M_n scale : ℕ} {m₁ m₂ : ι → Fin K}
    {x : BoxVert V ι K M_n scale} (h₁ : inCube M_n m₁ x) (h₂ : inCube M_n m₂ x) : m₁ = m₂ := by
  ext b
  have hlt1 : (m₁ b).1 * M_n < ((m₂ b).1 + 1) * M_n := by exact_mod_cast (h₁ b).1.trans_le (h₂ b).2
  have hlt2 : (m₂ b).1 * M_n < ((m₁ b).1 + 1) * M_n := by exact_mod_cast (h₂ b).1.trans_le (h₁ b).2
  have hM : 0 < M_n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero, mul_zero] at hlt1; omega
  have hle1 : (m₁ b).1 ≤ (m₂ b).1 := by
    by_contra hgt; have := Nat.mul_le_mul_right M_n (by omega : (m₂ b).1 + 1 ≤ (m₁ b).1); omega
  have hle2 : (m₂ b).1 ≤ (m₁ b).1 := by
    by_contra hgt; have := Nat.mul_le_mul_right M_n (by omega : (m₁ b).1 + 1 ≤ (m₂ b).1); omega
  omega

/-- The unique cube index `m : ι → Fin K` containing `x`. -/
def cubeOfVertex {V ι : Type*} {K M_n scale : ℕ} (x : BoxVert V ι K M_n scale) : ι → Fin K :=
  fun b ↦ ⟨(boxCoordNat (x.2 b) - 1) / (M_n * scale), by
    have ha1 := boxCoordNat_pos (x.2 b); have ha2 := boxCoordNat_le (x.2 b)
    have : K * M_n * scale = K * (M_n * scale) := by ring
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩

lemma inCube_cubeOfVertex {V ι : Type*} {K M_n scale : ℕ} (x : BoxVert V ι K M_n scale) :
    inCube M_n (cubeOfVertex x) x := fun b ↦ by
  have hscale : 0 < scale := scale_pos_of_mem_boxCoords (x.2 b).2
  have ha1 := boxCoordNat_pos (x.2 b); have ha2 := boxCoordNat_le (x.2 b)
  have hM : 0 < M_n := Nat.pos_of_ne_zero fun h0 ↦ by
    have hzero : K * M_n * scale = 0 := by simp [h0]
    omega
  have hsc_pos : (0 : ℚ) < (scale : ℚ) := Nat.cast_pos.mpr hscale
  let a := boxCoordNat (x.2 b); let k := (a - 1) / (M_n * scale)
  have hdiv : k * (M_n * scale) ≤ a - 1 := by rw [mul_comm]; exact Nat.mul_div_le _ _
  have hlt : a - 1 < (k + 1) * (M_n * scale) := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ _ (Nat.mul_pos hM hscale)
  rw [← boxCoordNat_cast (x.2 b), lt_div_iff₀ hsc_pos, div_le_iff₀ hsc_pos]
  change (k * M_n : ℕ) * (scale : ℚ) < (a : ℚ) ∧ (a : ℚ) ≤ ((k + 1) * M_n : ℕ) * (scale : ℚ)
  norm_cast
  have h1 : k * M_n * scale = k * (M_n * scale) := by ring
  have h2 : (k + 1) * M_n * scale = (k + 1) * (M_n * scale) := by ring
  omega

lemma existsUnique_inCube {V ι : Type*} {K M_n scale : ℕ} (x : BoxVert V ι K M_n scale) :
    ∃! m : ι → Fin K, inCube M_n m x :=
  ⟨cubeOfVertex x, inCube_cubeOfVertex x, fun _ hm ↦ eq_of_inCube hm (inCube_cubeOfVertex x)⟩

/-- Coordinate `b` of cube index `m` is tight (`m b = 0` or `m b + 1 = K`). -/
def IsTightCoord {ι : Type*} (K : ℕ) (m : ι → Fin K) (b : ι) : Prop :=
  (m b).1 = 0 ∨ (m b).1 + 1 = K

lemma isTightCoord_def {ι : Type*} (K : ℕ) (m : ι → Fin K) (b : ι) :
    IsTightCoord K m b = ((m b).1 = 0 ∨ (m b).1 + 1 = K) := by rfl

/-- Number of tight coordinates of `m : ι → Fin K`. -/
noncomputable def tightCount {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) : ℕ := by
  classical exact (Finset.univ.filter fun b ↦ IsTightCoord K m b).card

lemma tightCount_def {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) :
    tightCount K m = by
      classical exact (Finset.univ.filter fun b ↦ IsTightCoord K m b).card := by rfl

/-- Cube `m` lies in the interior (`0` tight coordinates). -/
def interiorBox {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) : Prop := tightCount K m = 0

lemma interiorBox_def {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) :
    interiorBox K m = (tightCount K m = 0) := by rfl

/-- Cube `m` has exactly one tight coordinate. -/
def oneTightBox {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) : Prop := tightCount K m = 1

lemma oneTightBox_def {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) :
    oneTightBox K m = (tightCount K m = 1) := by rfl

/-- Cube `m` has at least two tight coordinates. -/
def geTwoTightBox {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) : Prop := 2 ≤ tightCount K m

lemma geTwoTightBox_def {ι : Type*} [Fintype ι] (K : ℕ) (m : ι → Fin K) :
    geTwoTightBox K m = (2 ≤ tightCount K m) := by rfl

/-- Finite set of coordinates in `(k * M_n, (k + 1) * M_n] ∩ boxCoords`. -/
noncomputable def cubeCoordFinset (K M_n scale : ℕ) (k : Fin K) :
    Finset (BoxCoord K M_n scale) := by
  classical
  exact Finset.univ.filter fun q ↦
    ((k.1 * M_n : ℕ) : ℚ) < q.1 ∧ q.1 ≤ (((k.1 + 1) * M_n : ℕ) : ℚ)

lemma mem_cubeCoordFinset_iff {K M_n scale : ℕ} {k : Fin K} {q : BoxCoord K M_n scale} :
    q ∈ cubeCoordFinset K M_n scale k ↔
      ((k.1 * M_n : ℕ) : ℚ) < q.1 ∧ q.1 ≤ (((k.1 + 1) * M_n : ℕ) : ℚ) := by
  classical simp [cubeCoordFinset]

lemma card_cubeCoordFinset {K M_n scale : ℕ} (hscale : 0 < scale) (k : Fin K) :
    (cubeCoordFinset K M_n scale k).card = M_n * scale := by
  have hsc_pos : (0 : ℚ) < (scale : ℚ) := Nat.cast_pos.mpr hscale
  have hbij : (cubeCoordFinset K M_n scale k).card =
      (Finset.Icc (k.1 * M_n * scale + 1) ((k.1 + 1) * M_n * scale)).card := by
    refine Finset.card_bij (fun q _ ↦ boxCoordNat q) ?_ (fun _ _ _ _ h ↦ boxCoordNat_injective h) ?_
    · intro q hq
      rw [mem_cubeCoordFinset_iff, ← boxCoordNat_cast q, lt_div_iff₀ hsc_pos,
        div_le_iff₀ hsc_pos] at hq
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
    · intro a ha; rw [Finset.mem_Icc] at ha
      have hk := Nat.mul_le_mul_right scale (Nat.mul_le_mul_right M_n k.2)
      have hmem : ((a : ℚ) / (scale : ℚ)) ∈ boxCoords K M_n scale :=
        mem_boxCoords_iff.mpr ⟨a, by omega, ha.2.trans hk, rfl⟩
      refine ⟨⟨_, hmem⟩, mem_cubeCoordFinset_iff.mpr ?_, boxCoordNat_mk hscale hmem⟩
      rw [lt_div_iff₀ hsc_pos, div_le_iff₀ hsc_pos]
      exact ⟨by exact_mod_cast (by omega : k.1 * M_n * scale < a), by exact_mod_cast ha.2⟩
  rw [hbij, Nat.card_Icc]
  have : (k.1 + 1) * M_n * scale = k.1 * M_n * scale + M_n * scale := by ring
  omega

/-- Finite set of vertices `V_m` belonging to cube `m : ι → Fin K`. -/
noncomputable def cubeFinset {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K scale : ℕ} (M_n : ℕ) (m : ι → Fin K) : Finset (BoxVert V ι K M_n scale) := by
  classical exact Finset.univ.filter fun x ↦ inCube M_n m x

lemma mem_cubeFinset_iff {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K M_n scale : ℕ} {m : ι → Fin K} {x : BoxVert V ι K M_n scale} :
    x ∈ cubeFinset M_n m ↔ inCube M_n m x := by classical simp [cubeFinset]

lemma cubeFinset_disjoint {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K M_n scale : ℕ} {m₁ m₂ : ι → Fin K} (hne : m₁ ≠ m₂) :
    Disjoint (cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m₁)
      (cubeFinset M_n m₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (eq_of_inCube (mem_cubeFinset_iff.mp h₁) (mem_cubeFinset_iff.mp h₂))

lemma card_cubeFinset {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K M_n scale : ℕ} (hscale : 0 < scale) (m : ι → Fin K) :
    (cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m).card =
      Fintype.card V * (M_n * scale) ^ Fintype.card ι := by
  classical
  have heq : cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m =
      (Finset.univ : Finset V) ×ˢ Fintype.piFinset (fun b ↦ cubeCoordFinset K M_n scale (m b)) := by
    ext ⟨u, x⟩
    simp only [mem_cubeFinset_iff, inCube_def, Finset.mem_product, Finset.mem_univ,
      Fintype.mem_piFinset, mem_cubeCoordFinset_iff, true_and]
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_piFinset]
  congr 1; simp [card_cubeCoordFinset hscale]

/-- Interior vertices of `V_0` (lying in cubes with `tightCount = 0`). -/
noncomputable def interiorVerts {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) : Finset (BoxVert V ι K M_n scale) := by
  classical exact Finset.univ.filter fun x ↦ ∃ m : ι → Fin K, inCube M_n m x ∧ interiorBox K m

/-- Vertices of `V_0` in cubes with exactly one tight coordinate. -/
noncomputable def oneTightVerts {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) : Finset (BoxVert V ι K M_n scale) := by
  classical exact Finset.univ.filter fun x ↦ ∃ m : ι → Fin K, inCube M_n m x ∧ oneTightBox K m

/-- Vertices `V_0^+` of `V_0` in cubes with at least two tight coordinates. -/
noncomputable def geTwoTightVerts {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) : Finset (BoxVert V ι K M_n scale) := by
  classical exact Finset.univ.filter fun x ↦ ∃ m : ι → Fin K, inCube M_n m x ∧ geTwoTightBox K m

lemma mem_interiorVerts_iff {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K M_n scale : ℕ} {x : BoxVert V ι K M_n scale} :
    x ∈ interiorVerts K M_n scale ↔ ∃ m : ι → Fin K, inCube M_n m x ∧ interiorBox K m := by
  classical simp [interiorVerts]

lemma mem_oneTightVerts_iff {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K M_n scale : ℕ} {x : BoxVert V ι K M_n scale} :
    x ∈ oneTightVerts K M_n scale ↔ ∃ m : ι → Fin K, inCube M_n m x ∧ oneTightBox K m := by
  classical simp [oneTightVerts]

lemma mem_geTwoTightVerts_iff {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K M_n scale : ℕ} {x : BoxVert V ι K M_n scale} :
    x ∈ geTwoTightVerts K M_n scale ↔ ∃ m : ι → Fin K, inCube M_n m x ∧ geTwoTightBox K m := by
  classical simp [geTwoTightVerts]

lemma oneTightVerts_eq_biUnion {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    oneTightVerts (V := V) (ι := ι) K M_n scale = by
      classical
      exact (Finset.univ.filter (oneTightBox K)).biUnion
        (fun m ↦ cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m) := by
  classical
  ext x; simp only [mem_oneTightVerts_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_cubeFinset_iff]
  exact ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1⟩, fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1⟩⟩

lemma geTwoTightVerts_eq_biUnion {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    geTwoTightVerts (V := V) (ι := ι) K M_n scale = by
      classical
      exact (Finset.univ.filter (geTwoTightBox K)).biUnion
        (fun m ↦ cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m) := by
  classical
  ext x; simp only [mem_geTwoTightVerts_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_cubeFinset_iff]
  exact ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1⟩, fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1⟩⟩

lemma interiorVerts_disjoint_oneTightVerts {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    Disjoint (interiorVerts (V := V) (ι := ι) K M_n scale) (oneTightVerts K M_n scale) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases mem_interiorVerts_iff.mp h1 with ⟨m₁, hm₁, hi⟩
    rcases mem_oneTightVerts_iff.mp h2 with ⟨m₂, hm₂, ho⟩
    obtain rfl := eq_of_inCube hm₁ hm₂
    rw [interiorBox_def] at hi; rw [oneTightBox_def] at ho; omega

lemma interiorVerts_disjoint_geTwoTightVerts {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    Disjoint (interiorVerts (V := V) (ι := ι) K M_n scale) (geTwoTightVerts K M_n scale) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases mem_interiorVerts_iff.mp h1 with ⟨m₁, hm₁, hi⟩
    rcases mem_geTwoTightVerts_iff.mp h2 with ⟨m₂, hm₂, hg⟩
    obtain rfl := eq_of_inCube hm₁ hm₂
    rw [interiorBox_def] at hi; rw [geTwoTightBox_def] at hg; omega

lemma oneTightVerts_disjoint_geTwoTightVerts {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    Disjoint (oneTightVerts (V := V) (ι := ι) K M_n scale) (geTwoTightVerts K M_n scale) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases mem_oneTightVerts_iff.mp h1 with ⟨m₁, hm₁, ho⟩
    rcases mem_geTwoTightVerts_iff.mp h2 with ⟨m₂, hm₂, hg⟩
    obtain rfl := eq_of_inCube hm₁ hm₂
    rw [oneTightBox_def] at ho; rw [geTwoTightBox_def] at hg; omega

lemma interior_oneTight_disjoint_geTwoTight {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (K M_n scale : ℕ) :
    Disjoint
      ((interiorVerts (V := V) (ι := ι) K M_n scale).disjUnion (oneTightVerts K M_n scale)
        (interiorVerts_disjoint_oneTightVerts K M_n scale))
      (geTwoTightVerts K M_n scale) :=
  Finset.disjoint_left.mpr fun _ hx ↦ by
    rcases Finset.mem_disjUnion.mp hx with h1 | h2
    · exact (Finset.disjoint_left.mp (interiorVerts_disjoint_geTwoTightVerts K M_n scale)) h1
    · exact (Finset.disjoint_left.mp (oneTightVerts_disjoint_geTwoTightVerts K M_n scale)) h2

lemma disjUnion_tightVerts_eq_univ {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    ((interiorVerts (V := V) (ι := ι) K M_n scale).disjUnion (oneTightVerts K M_n scale)
      (interiorVerts_disjoint_oneTightVerts K M_n scale)).disjUnion
      (geTwoTightVerts K M_n scale) (interior_oneTight_disjoint_geTwoTight K M_n scale) =
      Finset.univ := by
  classical
  ext x; simp only [Finset.mem_disjUnion, mem_interiorVerts_iff, mem_oneTightVerts_iff,
    mem_geTwoTightVerts_iff, Finset.mem_univ, iff_true]
  let m := cubeOfVertex x; have hm := inCube_cubeOfVertex x
  by_cases h0 : tightCount K m = 0
  · exact Or.inl (Or.inl ⟨m, hm, h0⟩)
  · by_cases h1 : tightCount K m = 1
    · exact Or.inl (Or.inr ⟨m, hm, h1⟩)
    · exact Or.inr ⟨m, hm, by rw [geTwoTightBox_def]; omega⟩

end CubePartition

section LocalIsomorphism

lemma boxGraph_lift_existsUnique_iff {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale : ℕ} {x : BoxVert V ι K M_n scale} {v : V} (huv : G.Adj x.1 v) :
    (∃! y : BoxVert V ι K M_n scale, y.1 = v ∧ (boxGraph G β hβ K M_n scale).Adj x y) ↔
      ∀ b : ι, (x.2 b).1 + β b (x.1, v) ∈ boxCoords K M_n scale := by
  constructor
  · rintro ⟨⟨v', y⟩, ⟨rfl, hadj⟩, _⟩ b
    rw [show (x.2 b).1 + β b (x.1, v') = (y b).1 by linarith [(boxGraph_adj.mp hadj).2 b]]
    exact (y b).2
  · intro hmem
    refine ⟨(v, fun b ↦ ⟨(x.2 b).1 + β b (x.1, v), hmem b⟩),
      ⟨rfl, boxGraph_adj.mpr ⟨huv, fun b ↦ by simp only; ring⟩⟩, ?_⟩
    rintro ⟨v', y⟩ ⟨rfl, hadj⟩
    exact Prod.ext rfl (funext fun b ↦ BoxCoord.ext (by linarith [(boxGraph_adj.mp hadj).2 b]))

lemma boxGraph_lift_existsUnique_iff_bounds {V ι : Type*} {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale D_n : ℕ} (hD : 0 < D_n) (hdvd : D_n ∣ scale)
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {x : BoxVert V ι K M_n scale} {v : V} (huv : G.Adj x.1 v) :
    (∃! y : BoxVert V ι K M_n scale, y.1 = v ∧ (boxGraph G β hβ K M_n scale).Adj x y) ↔
      ∀ b : ι, 0 < (x.2 b).1 + β b (x.1, v) ∧ (x.2 b).1 + β b (x.1, v) ≤ (K * M_n : ℕ) := by
  rw [boxGraph_lift_existsUnique_iff huv]
  refine forall_congr' fun b ↦ ?_
  rcases hβ_den b x.1 v huv with ⟨z, hz⟩; rw [hz]
  exact boxCoords_add_intDiv_mem_iff (scale_pos_of_mem_boxCoords (x.2 b).2) hD hdvd (x.2 b).2 z

private lemma coord_lift_bounds_of_nonTight {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n scale : ℕ} {m : ι → Fin K} {x : BoxVert V ι K M_n scale} (hm : inCube M_n m x)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    {v : V} (huv : G.Adj x.1 v) {b : ι} (hb : ¬ IsTightCoord K m b) :
    0 < (x.2 b).1 + β b (x.1, v) ∧ (x.2 b).1 + β b (x.1, v) ≤ (K * M_n : ℕ) := by
  have hmb : 1 ≤ (m b).1 ∧ (m b).1 + 2 ≤ K := by
    have hlt := (m b).2; rw [isTightCoord_def] at hb; omega
  have hcube := hm b
  have hlow : (M_n : ℚ) < (x.2 b).1 :=
    lt_of_le_of_lt (by exact_mod_cast (by nlinarith [hmb.1] : M_n ≤ (m b).1 * M_n)) hcube.1
  have hhigh : (x.2 b).1 + (M_n : ℚ) ≤ (K * M_n : ℕ) := by
    have h1 : (((m b).1 + 1) * M_n : ℕ) + M_n ≤ K * M_n := by
      have := Nat.mul_le_mul_right M_n hmb.2; linarith
    have h2 : ((((m b).1 + 1) * M_n : ℕ) : ℚ) + (M_n : ℚ) ≤ (K * M_n : ℕ) := by exact_mod_cast h1
    linarith [hcube.2]
  have habs := abs_le.mp (hβ_bound b x.1 v huv); exact ⟨by linarith, by linarith⟩

lemma interior_lift_bounds {V ι : Type*} [Fintype ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n scale : ℕ} {m : ι → Fin K} (hint : interiorBox K m)
    {x : BoxVert V ι K M_n scale} (hm : inCube M_n m x)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    {v : V} (huv : G.Adj x.1 v) :
    ∀ b : ι, 0 < (x.2 b).1 + β b (x.1, v) ∧ (x.2 b).1 + β b (x.1, v) ≤ (K * M_n : ℕ) := fun b ↦
  coord_lift_bounds_of_nonTight hm hβ_bound huv fun hb ↦ by
    classical
    have hpos : 0 < tightCount K m := by
      rw [tightCount_def]
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    rw [interiorBox_def] at hint; omega

/-- Local isomorphism from the neighborhood of an interior vertex `x` in `boxGraph` to
`G.neighborSet x.1`. -/
noncomputable def interiorNeighborEquiv {V ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    {K M_n scale D_n : ℕ} (hD : 0 < D_n) (hdvd : D_n ∣ scale)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {m : ι → Fin K} (hint : interiorBox K m)
    {x : BoxVert V ι K M_n scale} (hm : inCube M_n m x) :
    (boxGraph G β hβ K M_n scale).neighborSet x ≃ G.neighborSet x.1 where
  toFun y := ⟨y.1.1, ((boxGraph_adj (hβ := hβ)).mp y.2).1⟩
  invFun v :=
    let hex : ∃! y, y.1 = v.1 ∧ (boxGraph G β hβ K M_n scale).Adj x y :=
      (boxGraph_lift_existsUnique_iff_bounds (hβ := hβ) hD hdvd hβ_den v.2).mpr
        (interior_lift_bounds hint hm hβ_bound v.2)
    ⟨hex.choose, hex.choose_spec.1.2⟩
  left_inv y := by
    have hy : (boxGraph G β hβ K M_n scale).Adj x y.1 := y.2
    have hex := (boxGraph_lift_existsUnique_iff_bounds (hβ := hβ) hD hdvd hβ_den
      ((boxGraph_adj (hβ := hβ)).mp hy).1).mpr
      (interior_lift_bounds hint hm hβ_bound ((boxGraph_adj (hβ := hβ)).mp hy).1)
    exact Subtype.ext (hex.choose_spec.2 y.1 ⟨rfl, hy⟩).symm
  right_inv v := by
    have hv : G.Adj x.1 v.1 := v.2
    have hex := (boxGraph_lift_existsUnique_iff_bounds (hβ := hβ) hD hdvd hβ_den hv).mpr
      (interior_lift_bounds hint hm hβ_bound hv)
    exact Subtype.ext hex.choose_spec.1.1

private lemma eq_of_oneTight_mem {ι : Type*} [Fintype ι] {K : ℕ} {m : ι → Fin K}
    (hone : oneTightBox K m) {b₀ b : ι} (hb₀ : IsTightCoord K m b₀) (hb : IsTightCoord K m b) :
    b = b₀ := by
  classical
  rw [oneTightBox_def, tightCount_def] at hone
  rcases Finset.card_eq_one.mp hone with ⟨c, hc⟩
  have h1 : b₀ ∈ ({c} : Finset ι) := hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩
  have h2 : b ∈ ({c} : Finset ι) := hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
  rw [Finset.mem_singleton] at h1 h2; exact h2.trans h1.symm

lemma boxGraph_lift_iff_of_oneTight_zero {V ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale D_n : ℕ} (hK : 2 ≤ K) (hD : 0 < D_n) (hdvd : D_n ∣ scale)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {m : ι → Fin K} (hone : oneTightBox K m) {b₀ : ι} (hb₀ : (m b₀).1 = 0)
    {x : BoxVert V ι K M_n scale} (hm : inCube M_n m x) {v : V} (huv : G.Adj x.1 v) :
    (∃! y : BoxVert V ι K M_n scale, y.1 = v ∧ (boxGraph G β hβ K M_n scale).Adj x y) ↔
      -β b₀ (x.1, v) < (x.2 b₀).1 := by
  rw [boxGraph_lift_existsUnique_iff_bounds hD hdvd hβ_den huv]
  refine ⟨fun h ↦ by linarith [(h b₀).1], fun hgt b ↦ ?_⟩
  by_cases hb : b = b₀
  · subst hb; have hcube := hm b; rw [hb₀, zero_add, one_mul] at hcube
    have hM : (M_n : ℚ) + (M_n : ℚ) ≤ (K * M_n : ℕ) :=
      by exact_mod_cast (by nlinarith : M_n + M_n ≤ K * M_n)
    have habs := abs_le.mp (hβ_bound b x.1 v huv); exact ⟨by linarith, by linarith⟩
  · exact coord_lift_bounds_of_nonTight hm hβ_bound huv
      fun htight ↦ hb (eq_of_oneTight_mem hone (Or.inl hb₀) htight)

lemma boxGraph_lift_iff_of_oneTight_top {V ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale D_n : ℕ} (hK : 2 ≤ K) (hD : 0 < D_n) (hdvd : D_n ∣ scale)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {m : ι → Fin K} (hone : oneTightBox K m) {b₀ : ι} (hb₀ : (m b₀).1 + 1 = K)
    {x : BoxVert V ι K M_n scale} (hm : inCube M_n m x) {v : V} (huv : G.Adj x.1 v) :
    (∃! y : BoxVert V ι K M_n scale, y.1 = v ∧ (boxGraph G β hβ K M_n scale).Adj x y) ↔
      (x.2 b₀).1 + β b₀ (x.1, v) ≤ (K * M_n : ℕ) := by
  rw [boxGraph_lift_existsUnique_iff_bounds hD hdvd hβ_den huv]
  refine ⟨fun h ↦ (h b₀).2, fun hle b ↦ ?_⟩
  by_cases hb : b = b₀
  · subst hb; have hcube := hm b; have h1 : 1 ≤ (m b).1 := by omega
    have hlow : (M_n : ℚ) < (x.2 b).1 :=
      lt_of_le_of_lt (by exact_mod_cast (by nlinarith : M_n ≤ (m b).1 * M_n)) hcube.1
    have habs := abs_le.mp (hβ_bound b x.1 v huv); exact ⟨by linarith, hle⟩
  · exact coord_lift_bounds_of_nonTight hm hβ_bound huv
      fun htight ↦ hb (eq_of_oneTight_mem hone (Or.inr hb₀) htight)

end LocalIsomorphism

section Deficiency

/-- Pullback `α^{n+1}(a, b) = α^n(p_0(a), p_0(b))` to pairs of box vertices. -/
noncomputable def alphaLift {V ι : Type*} {K M_n scale : ℕ} (α : V × V → ℝ)
    (p : BoxVert V ι K M_n scale × BoxVert V ι K M_n scale) : ℝ := α (p.1.1, p.2.1)

lemma alphaLift_def {V ι : Type*} {K M_n scale : ℕ} (α : V × V → ℝ)
    (p : BoxVert V ι K M_n scale × BoxVert V ι K M_n scale) :
    alphaLift α p = α (p.1.1, p.2.1) := by rfl

@[simp] lemma alphaLift_apply {V ι : Type*} {K M_n scale : ℕ} (α : V × V → ℝ)
    (x y : BoxVert V ι K M_n scale) :
    alphaLift (K := K) (M_n := M_n) (scale := scale) α (x, y) = α (x.1, y.1) := by rfl

/-- Net outflow deficiency of an edge function `f` at vertex `x` of `H`. -/
noncomputable def vertexDeficiency {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W × W → ℝ) (x : W) : ℝ := finiteVertexSum H f x

lemma vertexDeficiency_def {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W × W → ℝ) (x : W) : vertexDeficiency H f x = finiteVertexSum H f x := by rfl

/-- Total deficiency of an edge function `f` over a vertex set `S ⊆ W`. -/
noncomputable def setDeficiency {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W × W → ℝ) (S : Set W) : ℝ := by
  classical exact ∑ x : W, if x ∈ S then finiteVertexSum H f x else 0

lemma setDeficiency_def {W : Type*} [Fintype W] (H : SimpleGraph W) (f : W × W → ℝ) (S : Set W) :
    setDeficiency H f S = by
      classical exact ∑ x : W, if x ∈ S then finiteVertexSum H f x else 0 := by rfl

lemma setDeficiency_coe_finset {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W × W → ℝ) (S : Finset W) :
    setDeficiency H f (S : Set W) = ∑ x ∈ S, finiteVertexSum H f x := by
  classical
  rw [setDeficiency_def]
  trans ∑ x ∈ (Finset.univ : Finset W), if x ∈ S then finiteVertexSum H f x else 0
  · exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp_all
  · rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Deficiency of lifted `α` at `x ∈ V_0`. -/
noncomputable def boxDeficiency {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (K M_n scale : ℕ) (α : V × V → ℝ) (x : BoxVert V ι K M_n scale) : ℝ :=
  finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x

lemma boxDeficiency_def {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (K M_n scale : ℕ) (α : V × V → ℝ) (x : BoxVert V ι K M_n scale) :
    boxDeficiency G β hβ K M_n scale α x =
      finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x := by rfl

lemma boxDeficiency_eq_zero_of_interior {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale D_n : ℕ} (hD : 0 < D_n) (hdvd : D_n ∣ scale)
    {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {m : ι → Fin K} (hint : interiorBox K m)
    {x : BoxVert V ι K M_n scale} (hm : inCube M_n m x) :
    finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x = 0 := by
  classical
  let e := interiorNeighborEquiv G β hβ hD hdvd hβ_bound hβ_den hint hm
  have h1 : finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x =
      ∑ y : (boxGraph G β hβ K M_n scale).neighborSet x, α (x.1, y.1.1) := by
    rw [finiteVertexSum_eq_sum_neighborFinset,
      ← Finset.sum_coe_sort ((boxGraph G β hβ K M_n scale).neighborFinset x)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun y ↦
      (boxGraph G β hβ K M_n scale).mem_neighborFinset x y) _ _ fun _ ↦ rfl
  have h2 : finiteVertexSum G α x.1 = ∑ v : G.neighborSet x.1, α (x.1, v.1) := by
    rw [finiteVertexSum_eq_sum_neighborFinset, ← Finset.sum_coe_sort (G.neighborFinset x.1)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ G.mem_neighborFinset x.1 v)
      _ _ fun _ ↦ rfl
  rw [h1, Fintype.sum_equiv e (fun y ↦ α (x.1, y.1.1))
    (fun v : G.neighborSet x.1 ↦ α (x.1, v.1)) (fun _ ↦ rfl), ← h2]
  exact (isFiniteCirculation_iff.mp hα).2 x.1

lemma boxDeficiency_copy_invariant {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (α : V × V → ℝ) (r : ι → Fin s) (x : BoxVert V ι K M_n D_n) :
    finiteVertexSum (boxGraph G β hβ K M_n (s * D_n)) (alphaLift α) (copyEquiv hs hD (r, x)) =
      finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift α) x := by
  classical
  let φ := copyIso G β hβ (K := K) (M_n := M_n) hs hD hβ_den
  rw [finiteVertexSum_def, finiteVertexSum_def,
    ← Fintype.sum_equiv φ.toEquiv
      (fun p : (ι → Fin s) × BoxVert V ι K M_n D_n ↦
        if (boxGraph G β hβ K M_n (s * D_n)).Adj (copyEquiv hs hD (r, x)) (copyEquiv hs hD p) then
          α (x.1, p.2.1) else 0)
      (fun y ↦ if (boxGraph G β hβ K M_n (s * D_n)).Adj (copyEquiv hs hD (r, x)) y then
        alphaLift α (copyEquiv hs hD (r, x), y) else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hzero : ∀ r' : ι → Fin s, r' ≠ r →
      (∑ y : BoxVert V ι K M_n D_n,
        if (boxGraph G β hβ K M_n (s * D_n)).Adj (copyEquiv hs hD (r, x))
          (copyEquiv hs hD (r', y)) then α (x.1, y.1) else 0) = 0 := fun r' hr' ↦
    Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun hadj ↦
      False.elim (hr' ((φ.map_rel_iff).mp hadj).1.symm)
  rw [Finset.sum_eq_single r (fun r' _ hr' ↦ hzero r' hr') (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [copyEquiv_slice_adj_iff, alphaLift_apply]

lemma sum_cube_copy_invariant {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n s D_n : ℕ} (hs : 0 < s) (hD : 0 < D_n)
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (α : V × V → ℝ) (m : ι → Fin K) :
    (∑ x ∈ cubeFinset M_n m,
      finiteVertexSum (boxGraph G β hβ K M_n (s * D_n)) (alphaLift α) x) =
      ((s ^ Fintype.card ι : ℕ) : ℝ) *
        (∑ x ∈ cubeFinset M_n m,
          finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift α) x) := by
  classical
  simp only [cubeFinset, Finset.sum_filter]
  rw [← Fintype.sum_equiv (copyEquiv hs hD)
      (fun p : (ι → Fin s) × BoxVert V ι K M_n D_n ↦
        if inCube M_n m (copyEquiv hs hD p) then
          finiteVertexSum (boxGraph G β hβ K M_n (s * D_n)) (alphaLift α) (copyEquiv hs hD p)
        else 0)
      (fun y ↦ if inCube M_n m y then
        finiteVertexSum (boxGraph G β hβ K M_n (s * D_n)) (alphaLift α) y else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hslice : ∀ r : ι → Fin s,
      (∑ x : BoxVert V ι K M_n D_n, if inCube M_n m (copyEquiv hs hD (r, x)) then
          finiteVertexSum (boxGraph G β hβ K M_n (s * D_n)) (alphaLift α) (copyEquiv hs hD (r, x))
        else 0) =
      ∑ x : BoxVert V ι K M_n D_n, if inCube M_n m x then
        finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift α) x else 0 := fun r ↦
    Finset.sum_congr rfl fun x _ ↦ by
      rw [inCube_copyEquiv_iff, boxDeficiency_copy_invariant hs hD hβ_den]
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]

private lemma sum_boxGraph_vertex_oneTight {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale : ℕ} {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (x : BoxVert V ι K M_n scale) (cond : V → Prop) [DecidablePred cond]
    (hcond : ∀ v, G.Adj x.1 v →
      ((∃! y : BoxVert V ι K M_n scale, y.1 = v ∧ (boxGraph G β hβ K M_n scale).Adj x y) ↔
        cond v)) :
    finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x =
      - ∑ v : V, if G.Adj x.1 v ∧ ¬ cond v then α (x.1, v) else 0 := by
  classical
  have hbox : finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x =
      ∑ v : V, if G.Adj x.1 v ∧ cond v then α (x.1, v) else 0 := by
    rw [finiteVertexSum_eq_sum_neighborFinset]
    let S := (G.neighborFinset x.1).filter cond
    have hsum_nb : ∑ y ∈ (boxGraph G β hβ K M_n scale).neighborFinset x, alphaLift α (x, y) =
        ∑ v ∈ S, α (x.1, v) := by
      refine Finset.sum_bij (fun y _ ↦ y.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro y hy
        have hadj : (boxGraph G β hβ K M_n scale).Adj x y := by
          simpa [SimpleGraph.mem_neighborFinset] using hy
        have huv : G.Adj x.1 y.1 := (boxGraph_adj.mp hadj).1
        refine Finset.mem_filter.mpr ⟨by simpa [SimpleGraph.mem_neighborFinset] using huv,
          (hcond y.1 huv).mp ⟨y, ⟨rfl, hadj⟩, fun y' ⟨hy', hadj'⟩ ↦ Prod.ext hy'
            (funext fun b ↦ BoxCoord.ext (by
              have h1 := (boxGraph_adj.mp hadj).2 b; have h2 := (boxGraph_adj.mp hadj').2 b
              rw [hy'] at h2; linarith))⟩⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : (boxGraph G β hβ K M_n scale).Adj x y₁ := by
          simpa [SimpleGraph.mem_neighborFinset] using hy₁
        have h2 : (boxGraph G β hβ K M_n scale).Adj x y₂ := by
          simpa [SimpleGraph.mem_neighborFinset] using hy₂
        exact Prod.ext heq (funext fun b ↦ BoxCoord.ext (by
          have hb1 := (boxGraph_adj.mp h1).2 b; have hb2 := (boxGraph_adj.mp h2).2 b
          rw [heq] at hb1; linarith))
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvG, hcv⟩
        rcases (hcond v (by simpa [SimpleGraph.mem_neighborFinset] using hvG)).mpr hcv with
          ⟨y, ⟨rfl, hadj⟩, _⟩
        exact ⟨y, by simpa [SimpleGraph.mem_neighborFinset] using hadj, rfl⟩
    rw [hsum_nb, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp [S, SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  have hG : (∑ v : V, if G.Adj x.1 v then α (x.1, v) else 0) = 0 := by
    have h0 := (isFiniteCirculation_iff.mp hα).2 x.1
    rw [finiteVertexSum_def] at h0; convert h0
  have hadd : (∑ v : V, if G.Adj x.1 v ∧ cond v then α (x.1, v) else 0) +
      (∑ v : V, if G.Adj x.1 v ∧ ¬ cond v then α (x.1, v) else 0) =
      ∑ v : V, if G.Adj x.1 v then α (x.1, v) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by
      by_cases huv : G.Adj x.1 v <;> by_cases hcv : cond v <;> simp [huv, hcv]
  linarith

private lemma int_toNat_cast_eq_max (k : ℤ) : (k.toNat : ℝ) = max (k : ℝ) 0 := by
  by_cases h : 0 ≤ k
  · rw [show (k.toNat : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg h,
      max_eq_left (by exact_mod_cast h)]
  · have hle : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
    rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero, max_eq_right hle]

private lemma failCount_zero_case {K M_n scale D_n : ℕ} (hK : 1 ≤ K) (hD : 0 < D_n)
    (hs_pos : 0 < scale) (hdvd : D_n ∣ scale) (k : Fin K) (hk : k.1 = 0)
    {β_uv : ℚ} (hbound : |β_uv| ≤ (M_n : ℚ)) {z : ℤ} (hz : β_uv = (z : ℚ) / (D_n : ℚ)) :
    (((cubeCoordFinset K M_n scale k).filter fun q ↦ q.1 ≤ -β_uv).card : ℝ) =
      max (-(scale : ℝ) * (β_uv : ℝ)) 0 := by
  rcases hdvd with ⟨s, rfl⟩
  have hs : 0 < s := Nat.pos_of_mul_pos_left hs_pos
  have hsc_pos : (0 : ℚ) < ((D_n * s : ℕ) : ℚ) := Nat.cast_pos.mpr hs_pos
  have hneg : -β_uv = ((-z * (s : ℤ) : ℤ) : ℚ) / ((D_n * s : ℕ) : ℚ) := by
    rw [hz, intDiv_eq_mul_div hD hs z, ← neg_div]; push_cast; ring
  have h_le : -z * (s : ℤ) ≤ ((M_n * (D_n * s) : ℕ) : ℤ) := by
    have habs := (abs_le.mp hbound).1; have hq : -β_uv ≤ (M_n : ℚ) := by linarith
    rw [hneg, div_le_iff₀ hsc_pos] at hq; exact_mod_cast hq
  let t : ℕ := (-z * (s : ℤ)).toNat
  have ht_le : t ≤ M_n * (D_n * s) := by omega
  have hq_iff : ∀ q : BoxCoord K M_n (D_n * s),
      q.1 ≤ -β_uv ↔ (boxCoordNat q : ℤ) ≤ -z * (s : ℤ) := fun q ↦ by
    rw [← boxCoordNat_cast q, hneg, div_le_div_iff_of_pos_right hsc_pos]; norm_cast
  have hbij : ((cubeCoordFinset K M_n (D_n * s) k).filter fun q ↦ q.1 ≤ -β_uv).card =
      (Finset.Icc 1 t).card := by
    refine Finset.card_bij (fun q _ ↦ boxCoordNat q)
      (fun q hq ↦ Finset.mem_Icc.mpr ⟨boxCoordNat_pos q, by
        have h1 := (hq_iff q).mp (Finset.mem_filter.mp hq).2; omega⟩)
      (fun _ _ _ _ h ↦ boxCoordNat_injective h) (fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        have ha_le : a ≤ K * M_n * (D_n * s) := ha.2.trans (ht_le.trans (by nlinarith))
        have hmem : ((a : ℚ) / ((D_n * s : ℕ) : ℚ)) ∈ boxCoords K M_n (D_n * s) :=
          mem_boxCoords_iff.mpr ⟨a, ha.1, ha_le, rfl⟩
        refine ⟨⟨_, hmem⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, boxCoordNat_mk hs_pos hmem⟩
        · rw [mem_cubeCoordFinset_iff, hk, zero_mul, zero_add, one_mul, Nat.cast_zero]
          exact ⟨div_pos (Nat.cast_pos.mpr ha.1) hsc_pos,
            (div_le_iff₀ hsc_pos).mpr (by exact_mod_cast (ha.2.trans ht_le))⟩
        · exact (hq_iff ⟨_, hmem⟩).mpr (by rw [boxCoordNat_mk hs_pos hmem]; omega))
  have hcard : ((cubeCoordFinset K M_n (D_n * s) k).filter fun q ↦ q.1 ≤ -β_uv).card = t := by
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
  have hreal : -((D_n * s : ℕ) : ℝ) * (β_uv : ℝ) = ((-z * (s : ℤ) : ℤ) : ℝ) := by
    rw [hz]; push_cast; field_simp [Nat.cast_ne_zero.mpr hD.ne']
  rw [hcard, hreal]; exact int_toNat_cast_eq_max _

private lemma failCount_top_case {K M_n scale D_n : ℕ} (hK : 2 ≤ K) (hD : 0 < D_n)
    (hs_pos : 0 < scale) (hdvd : D_n ∣ scale) (k : Fin K) (hk : k.1 + 1 = K)
    {β_uv : ℚ} (hbound : |β_uv| ≤ (M_n : ℚ)) {z : ℤ} (hz : β_uv = (z : ℚ) / (D_n : ℚ)) :
    (((cubeCoordFinset K M_n scale k).filter fun q ↦ (K * M_n : ℕ) < q.1 + β_uv).card : ℝ) =
      max ((scale : ℝ) * (β_uv : ℝ)) 0 := by
  rcases hdvd with ⟨s, rfl⟩
  have hs : 0 < s := Nat.pos_of_mul_pos_left hs_pos
  have hsc_pos : (0 : ℚ) < ((D_n * s : ℕ) : ℚ) := Nat.cast_pos.mpr hs_pos
  have hpos_b : β_uv = ((z * (s : ℤ) : ℤ) : ℚ) / ((D_n * s : ℕ) : ℚ) := by
    rw [hz, intDiv_eq_mul_div hD hs z]
  have h_le : z * (s : ℤ) ≤ ((M_n * (D_n * s) : ℕ) : ℤ) := by
    have habs := (abs_le.mp hbound).2; rw [hpos_b, div_le_iff₀ hsc_pos] at habs; exact_mod_cast habs
  let N : ℕ := K * M_n * (D_n * s); let t : ℕ := (z * (s : ℤ)).toNat
  have ht_le : t ≤ M_n * (D_n * s) := by omega
  have hM_le_N : M_n * (D_n * s) ≤ N := by dsimp [N]; nlinarith
  have hk_mul : k.1 * M_n * (D_n * s) = N - M_n * (D_n * s) := by
    have h1 : (k.1 + 1) * M_n * (D_n * s) = k.1 * M_n * (D_n * s) + M_n * (D_n * s) := by ring
    rw [hk] at h1; change N = _ at h1; omega
  have hq_iff : ∀ q : BoxCoord K M_n (D_n * s),
      (K * M_n : ℕ) < q.1 + β_uv ↔ (N : ℤ) < (boxCoordNat q : ℤ) + z * (s : ℤ) := fun q ↦ by
    rw [← boxCoordNat_cast q, hpos_b, ← add_div, lt_div_iff₀ hsc_pos,
      show ((K * M_n : ℕ) : ℚ) * ((D_n * s : ℕ) : ℚ) = ((N : ℤ) : ℚ) by
        dsimp [N]; push_cast; ring]
    norm_cast
  have hbij : ((cubeCoordFinset K M_n (D_n * s) k).filter fun q ↦
      (K * M_n : ℕ) < q.1 + β_uv).card = (Finset.Icc (N - t + 1) N).card := by
    refine Finset.card_bij (fun q _ ↦ boxCoordNat q)
      (fun q hq ↦ Finset.mem_Icc.mpr
        ⟨by have h1 := (hq_iff q).mp (Finset.mem_filter.mp hq).2; omega, boxCoordNat_le q⟩)
      (fun _ _ _ _ h ↦ boxCoordNat_injective h) (fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        have hmem : ((a : ℚ) / ((D_n * s : ℕ) : ℚ)) ∈ boxCoords K M_n (D_n * s) :=
          mem_boxCoords_iff.mpr ⟨a, by omega, ha.2, rfl⟩
        refine ⟨⟨_, hmem⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, boxCoordNat_mk hs_pos hmem⟩
        · rw [mem_cubeCoordFinset_iff, hk, lt_div_iff₀ hsc_pos, div_le_iff₀ hsc_pos]
          exact ⟨by exact_mod_cast (by omega : k.1 * M_n * (D_n * s) < a), by exact_mod_cast ha.2⟩
        · exact (hq_iff ⟨_, hmem⟩).mpr (by rw [boxCoordNat_mk hs_pos hmem]; omega))
  have hcard : ((cubeCoordFinset K M_n (D_n * s) k).filter fun q ↦
      (K * M_n : ℕ) < q.1 + β_uv).card = t := by rw [hbij, Nat.card_Icc]; omega
  have hreal : ((D_n * s : ℕ) : ℝ) * (β_uv : ℝ) = ((z * (s : ℤ) : ℤ) : ℝ) := by
    rw [hz]; push_cast; field_simp [Nat.cast_ne_zero.mpr hD.ne']
  rw [hcard, hreal]; exact int_toNat_cast_eq_max _

private lemma sum_max_mul_antisymm_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α g : V × V → ℝ) (hα : ∀ u v, G.Adj u v → α (v, u) = -α (u, v))
    (hg : ∀ u v, G.Adj u v → g (v, u) = -g (u, v))
    (horth : (∑ u : V, ∑ v : V, if G.Adj u v then α (u, v) * g (u, v) else (0 : ℝ)) = 0) :
    (∑ u : V, ∑ v : V, if G.Adj u v then max (g (u, v)) 0 * α (u, v) else (0 : ℝ)) = 0 := by
  let S : ℝ := ∑ u : V, ∑ v : V, if G.Adj u v then max (g (u, v)) 0 * α (u, v) else 0
  have hS : S = ∑ u : V, ∑ v : V, if G.Adj u v then max (-g (u, v)) 0 * (-α (u, v)) else 0 := by
    dsimp [S]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, huv.symm, ↓reduceIte, hg u v huv, hα u v huv]
    · simp only [huv, show ¬ G.Adj v u from fun h ↦ huv h.symm, ↓reduceIte]
  have h2S : S + S = 0 := by
    conv_lhs => rhs; rw [hS]
    dsimp [S]; simp_rw [← Finset.sum_add_distrib]
    have hstep : ∀ u v : V,
        (if G.Adj u v then max (g (u, v)) 0 * α (u, v) else 0) +
          (if G.Adj u v then max (-g (u, v)) 0 * (-α (u, v)) else 0) =
          if G.Adj u v then α (u, v) * g (u, v) else 0 := fun u v ↦ by
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte]
        have hmax : max (g (u, v)) 0 - max (-g (u, v)) 0 = g (u, v) := by
          rcases le_total (g (u, v)) 0 with h | h <;> simp [h, neg_nonneg.mpr, neg_nonpos.mpr]
        rw [show max (g (u, v)) 0 * α (u, v) + max (-g (u, v)) 0 * (-α (u, v)) =
          (max (g (u, v)) 0 - max (-g (u, v)) 0) * α (u, v) by ring, hmax, mul_comm]
      · simp [huv]
    simp_rw [hstep]; exact horth
  change S = 0; linarith

private lemma sum_adj_mul_eq_zero_of_finiteEdgeInner {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α g : V × V → ℝ) (horth : finiteEdgeInner G α g = 0) :
    (∑ u : V, ∑ v : V, if G.Adj u v then α (u, v) * g (u, v) else (0 : ℝ)) = 0 := by
  classical
  by_cases h0 : dirEdgeCount G = 0
  · refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
      ite_eq_right_iff.mpr fun huv ↦ False.elim ?_
    have hle : (G.neighborSet u).ncard ≤ dirEdgeCount G := by
      rw [dirEdgeCount_def]
      exact Finset.single_le_sum (f := fun w ↦ (G.neighborSet w).ncard)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    have hmt : G.neighborSet u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    exact (Set.notMem_empty v) (hmt ▸ huv)
  · rw [finiteEdgeInner_def, div_eq_zero_iff] at horth
    convert horth.resolve_right (Nat.cast_ne_zero.mpr h0)

private lemma sum_cube_oneTight_fail {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K M_n scale : ℕ} (m : ι → Fin K) (b₀ : ι)
    (α : V × V → ℝ) (P : V → V → BoxCoord K M_n scale → Prop) [∀ u v, DecidablePred (P u v)]
    (g : V × V → ℝ) (hα_anti : ∀ u v, G.Adj u v → α (v, u) = -α (u, v))
    (hg_anti : ∀ u v, G.Adj u v → g (v, u) = -g (u, v))
    (horth : (∑ u : V, ∑ v : V, if G.Adj u v then α (u, v) * g (u, v) else (0 : ℝ)) = 0)
    (hcard : ∀ u v, G.Adj u v →
      (((cubeCoordFinset K M_n scale (m b₀)).filter fun q₀ ↦ P u v q₀).card : ℝ) =
        max (g (u, v)) 0) :
    (∑ x ∈ cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m,
      - ∑ v : V, if G.Adj x.1 v ∧ P x.1 v (x.2 b₀) then α (x.1, v) else (0 : ℝ)) = 0 := by
  classical
  let restSet := Fintype.piFinset fun b : {b : ι // b ≠ b₀} ↦ cubeCoordFinset K M_n scale (m b.1)
  let eVert : BoxVert V ι K M_n scale ≃
      V × BoxCoord K M_n scale × ({b : ι // b ≠ b₀} → BoxCoord K M_n scale) :=
    { toFun := fun x ↦ (x.1, x.2 b₀, fun b ↦ x.2 b.1)
      invFun := fun p ↦ (p.1, fun b ↦ if h : b = b₀ then p.2.1 else p.2.2 ⟨b, h⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun b ↦ by by_cases h : b = b₀ <;> simp [h])
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by simp)
        (funext fun ⟨b, hb⟩ ↦ by simp [hb])) }
  have hcond_eq : ∀ u q₀ rest, inCube M_n m (eVert.symm (u, q₀, rest)) ↔
      q₀ ∈ cubeCoordFinset K M_n scale (m b₀) ∧ rest ∈ restSet := fun u q₀ rest ↦ by
    simp only [inCube_def, mem_cubeCoordFinset_iff, restSet, Fintype.mem_piFinset]
    refine ⟨fun h ↦ ⟨by simpa [eVert] using h b₀, fun b ↦ by simpa [eVert, b.2] using h b.1⟩,
      fun ⟨hq₀, hrest⟩ b ↦ by by_cases h : b = b₀ <;> [subst h; skip] <;> simp_all [eVert]⟩
  simp only [cubeFinset, Finset.sum_filter]
  rw [Fintype.sum_equiv eVert
      (fun x ↦ if inCube M_n m x then
        - ∑ v : V, if G.Adj x.1 v ∧ P x.1 v (x.2 b₀) then α (x.1, v) else 0 else 0)
      (fun p ↦ if inCube M_n m (eVert.symm p) then
        - ∑ v : V, if G.Adj p.1 v ∧ P p.1 v p.2.1 then α (p.1, v) else 0 else 0)
      (fun x ↦ by dsimp; rw [eVert.symm_apply_apply]; rfl)]
  simp_rw [Fintype.sum_prod_type]
  have hsplit : ∀ u : V,
      (∑ q₀ : BoxCoord K M_n scale, ∑ rest : {b : ι // b ≠ b₀} → BoxCoord K M_n scale,
        if inCube M_n m (eVert.symm (u, q₀, rest)) then
          - ∑ v : V, if G.Adj u v ∧ P u v q₀ then α (u, v) else 0 else 0) =
      (restSet.card : ℝ) * ∑ q₀ ∈ cubeCoordFinset K M_n scale (m b₀),
        - ∑ v : V, if G.Adj u v ∧ P u v q₀ then α (u, v) else 0 := fun u ↦ by
    simp_rw [hcond_eq]
    have hq_ite : ∀ q₀ : BoxCoord K M_n scale,
        (∑ rest : {b : ι // b ≠ b₀} → BoxCoord K M_n scale,
          if q₀ ∈ cubeCoordFinset K M_n scale (m b₀) ∧ rest ∈ restSet then
            - ∑ v : V, if G.Adj u v ∧ P u v q₀ then α (u, v) else 0 else 0) =
        if q₀ ∈ cubeCoordFinset K M_n scale (m b₀) then
          (restSet.card : ℝ) * (- ∑ v : V, if G.Adj u v ∧ P u v q₀ then α (u, v) else 0)
        else 0 := fun q₀ ↦ by
      by_cases hq : q₀ ∈ cubeCoordFinset K M_n scale (m b₀) <;>
        simp [hq, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hq_ite]
    change ∑ q₀ ∈ Finset.univ, _ = _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_neg_distrib]
  have hswap : (∑ u : V, ∑ q₀ ∈ cubeCoordFinset K M_n scale (m b₀),
      ∑ v : V, if G.Adj u v ∧ P u v q₀ then α (u, v) else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v then max (g (u, v)) 0 * α (u, v) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
    by_cases huv : G.Adj u v
    · simp only [huv, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      convert congrArg (· * α (u, v)) (hcard u v huv)
    · simp [huv]
  rw [hswap, sum_max_mul_antisymm_eq_zero G α g hα_anti hg_anti horth, neg_zero, mul_zero]

/-- **Deficiency Lemma**: on any box `V_m` with a single tight coordinate, the total
deficiency of `alphaLift α` vanishes. -/
theorem deficiency_eq_zero_of_oneTight {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale D_n : ℕ} (hK : 2 ≤ K) (hD : 0 < D_n) (hdvd : D_n ∣ scale)
    {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (h_orth : ∀ b : ι, finiteEdgeInner G α (fun p ↦ (β b p : ℝ)) = 0)
    {m : ι → Fin K} (hm : tightCount K m = 1) :
    (∑ x ∈ cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m,
      finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x) = 0 := by
  classical
  have hone : oneTightBox K m := hm; rw [tightCount_def] at hm
  rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun b ↦ IsTightCoord K m b).card)
    with ⟨b₀, hb₀_mem⟩
  have hb₀ : IsTightCoord K m b₀ := (Finset.mem_filter.mp hb₀_mem).2
  by_cases hs_pos : 0 < scale
  · have hzero_orth : ∑ u : V, ∑ v : V,
        (if G.Adj u v then α (u, v) * ((scale : ℝ) * (β b₀ (u, v) : ℝ)) else 0) = 0 := by
      have h1 := sum_adj_mul_eq_zero_of_finiteEdgeInner G α (fun p ↦ (β b₀ p : ℝ)) (h_orth b₀)
      simp_rw [show ∀ u v, (if G.Adj u v then α (u, v) * ((scale : ℝ) * (β b₀ (u, v) : ℝ))
          else 0) = (scale : ℝ) * (if G.Adj u v then α (u, v) * (β b₀ (u, v) : ℝ) else 0) from
        fun _ _ ↦ by split_ifs <;> ring, ← Finset.mul_sum, h1, mul_zero]
    have hg_anti : ∀ u v, G.Adj u v →
        (scale : ℝ) * (β b₀ (v, u) : ℝ) = -((scale : ℝ) * (β b₀ (u, v) : ℝ)) := fun u v huv ↦ by
      rw [hβ b₀ u v huv]; push_cast; ring
    have hα_anti := (isFiniteCirculation_iff.mp hα).1
    rcases hb₀ with hb₀_zero | hb₀_top
    · have hvertex : ∀ x ∈ cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m,
          finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x =
            - ∑ v : V, if G.Adj x.1 v ∧ (x.2 b₀).1 ≤ -β b₀ (x.1, v) then α (x.1, v) else 0 :=
        fun x hx ↦ by
          simpa only [not_lt] using sum_boxGraph_vertex_oneTight hα x
            (fun v ↦ -β b₀ (x.1, v) < (x.2 b₀).1)
            (fun v huv ↦ boxGraph_lift_iff_of_oneTight_zero hK hD hdvd hβ_bound hβ_den hone
              hb₀_zero (mem_cubeFinset_iff.mp hx) huv)
      rw [Finset.sum_congr rfl hvertex]
      refine sum_cube_oneTight_fail m b₀ α (fun u v q₀ ↦ q₀.1 ≤ -β b₀ (u, v))
        (fun p ↦ -((scale : ℝ) * (β b₀ p : ℝ))) hα_anti
        (fun u v huv ↦ by rw [hg_anti u v huv, neg_neg]) ?_ fun u v huv ↦ by
          rcases hβ_den b₀ u v huv with ⟨z, hz⟩
          simpa only [neg_mul] using failCount_zero_case (by omega) hD hs_pos hdvd (m b₀)
            hb₀_zero (hβ_bound b₀ u v huv) hz
      simp_rw [show ∀ u v, (if G.Adj u v then α (u, v) * -((scale : ℝ) * (β b₀ (u, v) : ℝ))
          else 0) = -(if G.Adj u v then α (u, v) * ((scale : ℝ) * (β b₀ (u, v) : ℝ)) else 0)
          from fun _ _ ↦ by split_ifs <;> ring, Finset.sum_neg_distrib, hzero_orth, neg_zero]
    · have hvertex : ∀ x ∈ cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m,
          finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x =
            - ∑ v : V, if G.Adj x.1 v ∧ (K * M_n : ℕ) < (x.2 b₀).1 + β b₀ (x.1, v)
              then α (x.1, v) else 0 := fun x hx ↦ by
        simpa only [not_le] using sum_boxGraph_vertex_oneTight hα x
          (fun v ↦ (x.2 b₀).1 + β b₀ (x.1, v) ≤ (K * M_n : ℕ))
          (fun v huv ↦ boxGraph_lift_iff_of_oneTight_top hK hD hdvd hβ_bound hβ_den hone
            hb₀_top (mem_cubeFinset_iff.mp hx) huv)
      rw [Finset.sum_congr rfl hvertex]
      exact sum_cube_oneTight_fail m b₀ α (fun u v q₀ ↦ (K * M_n : ℕ) < q₀.1 + β b₀ (u, v))
        (fun p ↦ (scale : ℝ) * (β b₀ p : ℝ)) hα_anti hg_anti hzero_orth fun u v huv ↦ by
          rcases hβ_den b₀ u v huv with ⟨z, hz⟩
          exact failCount_top_case hK hD hs_pos hdvd (m b₀) hb₀_top (hβ_bound b₀ u v huv) hz
  · obtain rfl : scale = 0 := Nat.eq_zero_of_not_pos hs_pos
    exact Finset.sum_eq_zero fun x _ ↦
      False.elim (Nat.not_lt_zero 0 (scale_pos_of_mem_boxCoords (x.2 b₀).2))

lemma sum_finiteVertexSum_eq_zero_of_antisymm {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W × W → ℝ) (hf : ∀ x y, H.Adj x y → f (y, x) = -f (x, y)) :
    (∑ x : W, finiteVertexSum H f x) = 0 := by
  classical
  simp_rw [finiteVertexSum_def]
  let S : ℝ := ∑ x : W, ∑ y : W, if H.Adj x y then f (x, y) else 0
  have hS : S = ∑ x : W, ∑ y : W, if H.Adj x y then -f (x, y) else 0 := by
    dsimp [S]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : H.Adj x y
    · simp only [hxy, hxy.symm, ↓reduceIte, hf x y hxy]
    · simp only [hxy, show ¬ H.Adj y x from fun h ↦ hxy h.symm, ↓reduceIte]
  have h2S : S + S = 0 := by
    conv_lhs => rhs; rw [hS]
    dsimp [S]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      by_cases hxy : H.Adj x y <;> simp [hxy]
  change S = 0; linarith

/-- Vanishing of total deficiency on the multi-tight boundary `V_0^+`. -/
theorem deficiency_eq_zero_of_geTwoTight {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n scale D_n : ℕ} (hK : 2 ≤ K) (hD : 0 < D_n) (hdvd : D_n ∣ scale)
    {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (h_orth : ∀ b : ι, finiteEdgeInner G α (fun p ↦ (β b p : ℝ)) = 0) :
    (∑ x ∈ geTwoTightVerts (V := V) (ι := ι) K M_n scale,
      finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x) = 0 := by
  classical
  have htotal : (∑ x : BoxVert V ι K M_n scale,
      finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x) = 0 :=
    sum_finiteVertexSum_eq_zero_of_antisymm _ (alphaLift α)
      fun x y hxy ↦ (isFiniteCirculation_iff.mp hα).1 x.1 y.1 (boxGraph_adj.mp hxy).1
  have hint : (∑ x ∈ interiorVerts (V := V) (ι := ι) K M_n scale,
      finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases mem_interiorVerts_iff.mp hx with ⟨m, hm, hi⟩
      exact boxDeficiency_eq_zero_of_interior hD hdvd hα hβ_bound hβ_den hi hm
  have hone : (∑ x ∈ oneTightVerts (V := V) (ι := ι) K M_n scale,
      finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x) = 0 := by
    rw [oneTightVerts_eq_biUnion, Finset.sum_biUnion fun _ _ _ _ hne ↦ cubeFinset_disjoint hne]
    exact Finset.sum_eq_zero fun m hm ↦ deficiency_eq_zero_of_oneTight
      hK hD hdvd hα hβ_bound hβ_den h_orth (Finset.mem_filter.mp hm).2
  have hsum1 := Finset.sum_disjUnion
    (interiorVerts_disjoint_oneTightVerts (V := V) (ι := ι) K M_n scale)
    (f := fun x ↦ finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x)
  have hsum2 := Finset.sum_disjUnion (interior_oneTight_disjoint_geTwoTight K M_n scale)
    (f := fun x ↦ finiteVertexSum (boxGraph G β hβ K M_n scale) (alphaLift α) x)
  rw [disjUnion_tightVerts_eq_univ] at hsum2; linarith

/-- Vanishing of total deficiency on `\underline{V}_0^+` in `boxCopyGraph`. -/
theorem boxCopyDeficiency_eq_zero_of_geTwoTight {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n D_n : ℕ} (hK : 2 ≤ K) (hD : 0 < D_n)
    {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (h_orth : ∀ b : ι, finiteEdgeInner G α (fun p ↦ (β b p : ℝ)) = 0) :
    (∑ x ∈ geTwoTightVerts (V := V) (ι := ι) K M_n D_n,
      finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift α) x) = 0 :=
  deficiency_eq_zero_of_geTwoTight hK hD dvd_rfl hα hβ_bound hβ_den h_orth

end Deficiency

section BoundarySizeBounds

private lemma card_tightFin_le (K : ℕ) :
    (Finset.univ.filter fun k : Fin K ↦ k.1 = 0 ∨ k.1 + 1 = K).card ≤ 2 := by
  by_cases hK : 0 < K
  · have hsub : (Finset.univ.filter fun k : Fin K ↦ k.1 = 0 ∨ k.1 + 1 = K) ⊆
        ({⟨0, hK⟩, ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩} : Finset (Fin K)) := fun k hk ↦ by
      rcases (Finset.mem_filter.mp hk).2 with h0 | htop
      · simp [Fin.ext_iff, h0]
      · simp [Fin.ext_iff, show k.1 = K - 1 by omega]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK; simp

private lemma card_cubeIndices_tightOn_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (s : Finset ι) :
    (Finset.univ.filter fun m : ι → Fin K ↦ ∀ b ∈ s, (m b).1 = 0 ∨ (m b).1 + 1 = K).card ≤
      2 ^ s.card * K ^ (Fintype.card ι - s.card) := by
  classical
  let e : (ι → Fin K) ≃ (s → Fin K) × ({b : ι // b ∉ s} → Fin K) :=
    { toFun := fun m ↦ (fun b ↦ m b.1, fun b ↦ m b.1)
      invFun := fun p b ↦ if h : b ∈ s then p.1 ⟨b, h⟩ else p.2 ⟨b, h⟩
      left_inv := fun m ↦ by ext b; by_cases h : b ∈ s <;> simp [h]
      right_inv := fun ⟨_, _⟩ ↦ by ext ⟨b, hb⟩ <;> simp [hb] }
  let T := Finset.univ.filter fun k : Fin K ↦ k.1 = 0 ∨ k.1 + 1 = K
  let S := (Fintype.piFinset fun _ : s ↦ T) ×ˢ (Finset.univ : Finset ({b : ι // b ∉ s} → Fin K))
  have himg : (Finset.univ.filter fun m : ι → Fin K ↦
      ∀ b ∈ s, (m b).1 = 0 ∨ (m b).1 + 1 = K).card = S.card := by
    refine Finset.card_bij (fun m _ ↦ e m) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · exact fun m hm ↦ Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2 b.1 b.2⟩,
        Finset.mem_univ _⟩
    · intro p hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩,
        e.apply_symm_apply p⟩
      simpa [e, hb] using (Finset.mem_filter.mp
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1 ⟨b, hb⟩)).2
  rw [himg, Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe]
  exact Nat.mul_le_mul_right _
    ((Finset.prod_le_prod fun _ _ ↦ card_tightFin_le K).trans (by simp))

private lemma card_tightVerts_sub_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale j : ℕ) (hj : 0 < j) (S : Finset (BoxVert V ι K M_n scale))
    (hS : ∀ x ∈ S, ∃ m : ι → Fin K, inCube M_n m x ∧ j ≤ tightCount K m) :
    K ^ j * S.card ≤
      2 ^ j * (Fintype.card ι).choose j * Fintype.card (BoxVert V ι K M_n scale) := by
  classical
  by_cases hK : K = 0
  · subst hK; simp [Nat.zero_pow hj]
  by_cases hι : Fintype.card ι < j
  · have hzero : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      rcases hS x hx with ⟨m, _, hm⟩; rw [tightCount_def] at hm
      have hle := Finset.card_le_univ (Finset.univ.filter fun b ↦ IsTightCoord K m b); omega
    rw [hzero, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  have hj_le : j ≤ Fintype.card ι := Nat.le_of_not_lt hι
  by_cases hsc : scale = 0
  · subst hsc
    rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι) with ⟨b⟩
    have hzero : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦
      Nat.not_lt_zero 0 (scale_pos_of_mem_boxCoords (x.2 b).2)
    rw [hzero, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  have hsc_pos : 0 < scale := Nat.pos_of_ne_zero hsc
  let M := Finset.univ.filter fun m : ι → Fin K ↦ j ≤ tightCount K m
  have hS_sub : S ⊆ M.biUnion
      (fun m ↦ cubeFinset (V := V) (ι := ι) (K := K) (scale := scale) M_n m) := by
    intro x hx; rcases hS x hx with ⟨m, hm1, hm2⟩
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm2⟩,
      mem_cubeFinset_iff.mpr hm1⟩
  have hS_le : S.card ≤ M.card * (Fintype.card V * (M_n * scale) ^ Fintype.card ι) := by
    refine (Finset.card_le_card hS_sub).trans ?_
    rw [Finset.card_biUnion fun _ _ _ _ hne ↦ cubeFinset_disjoint hne,
      Finset.sum_congr rfl fun m _ ↦ card_cubeFinset hsc_pos m, Finset.sum_const, smul_eq_mul]
  have hM_sub : M ⊆ ((Finset.univ : Finset ι).powersetCard j).biUnion fun s ↦
      Finset.univ.filter fun m : ι → Fin K ↦ ∀ b ∈ s, (m b).1 = 0 ∨ (m b).1 + 1 = K := by
    intro m hm
    rcases Finset.exists_subset_card_eq (Finset.mem_filter.mp hm).2 with ⟨s, hs_sub, hs_card⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun b hb ↦ by
        simpa [isTightCoord_def] using (Finset.mem_filter.mp (hs_sub hb)).2⟩⟩
  have hM_le : M.card ≤ (Fintype.card ι).choose j * (2 ^ j * K ^ (Fintype.card ι - j)) := by
    refine (Finset.card_le_card hM_sub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ s ∈ (Finset.univ : Finset ι).powersetCard j,
          (Finset.univ.filter fun m : ι → Fin K ↦ ∀ b ∈ s, (m b).1 = 0 ∨ (m b).1 + 1 = K).card
        ≤ ∑ _s ∈ (Finset.univ : Finset ι).powersetCard j, (2 ^ j * K ^ (Fintype.card ι - j)) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [← (Finset.mem_powersetCard.mp hs).2]
          convert card_cubeIndices_tightOn_le K s
      _ = (Fintype.card ι).choose j * (2 ^ j * K ^ (Fintype.card ι - j)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  have hpow : K ^ j * ((Fintype.card ι).choose j * (2 ^ j * K ^ (Fintype.card ι - j))) =
      2 ^ j * (Fintype.card ι).choose j * K ^ Fintype.card ι := by
    rw [show K ^ j * ((Fintype.card ι).choose j * (2 ^ j * K ^ (Fintype.card ι - j))) =
      2 ^ j * (Fintype.card ι).choose j * (K ^ (Fintype.card ι - j) * K ^ j) by ring,
      ← pow_add, Nat.sub_add_cancel hj_le]
  calc K ^ j * S.card
      ≤ K ^ j * M.card * (Fintype.card V * (M_n * scale) ^ Fintype.card ι) := by
        linarith [Nat.mul_le_mul_left (K ^ j) hS_le]
    _ ≤ (2 ^ j * (Fintype.card ι).choose j * K ^ Fintype.card ι) *
          (Fintype.card V * (M_n * scale) ^ Fintype.card ι) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (K ^ j) hM_le).trans hpow.le)
    _ = 2 ^ j * (Fintype.card ι).choose j * Fintype.card (BoxVert V ι K M_n scale) := by
        rw [card_boxVert hsc_pos, show K * M_n * scale = K * (M_n * scale) by ring, mul_pow]; ring

/-- Exact integer bound `K * |V_0^{1-tight}| ≤ 2 * |ι| * |V_0|` for single-tight boxes. -/
theorem card_oneTightVerts_le_nat {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    K * (oneTightVerts (V := V) (ι := ι) K M_n scale).card ≤
      2 * Fintype.card ι * Fintype.card (BoxVert V ι K M_n scale) := by
  have h := card_tightVerts_sub_le K M_n scale 1 Nat.one_pos
    (oneTightVerts (V := V) (ι := ι) K M_n scale) fun x hx ↦ by
      rcases mem_oneTightVerts_iff.mp hx with ⟨m, hm1, hm2⟩
      exact ⟨m, hm1, by rw [oneTightBox_def] at hm2; omega⟩
  simpa only [pow_one, Nat.choose_one_right] using h

/-- Boundary proportion bound `|V_0^{1-tight}| ≤ (2 * |ι| / K) * |V_0|`. -/
theorem card_oneTightVerts_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : 0 < K) (M_n scale : ℕ) :
    ((oneTightVerts (V := V) (ι := ι) K M_n scale).card : ℝ) ≤
      (2 * (Fintype.card ι : ℝ)) / (K : ℝ) *
        (Fintype.card (BoxVert V ι K M_n scale) : ℝ) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hK), mul_comm]
  exact_mod_cast card_oneTightVerts_le_nat (V := V) (ι := ι) K M_n scale

/-- Exact integer bound `K^2 * |V_0^+| ≤ 4 * choose(|ι|, 2) * |V_0|` for `geTwoTightVerts`. -/
theorem card_geTwoTightVerts_le_nat {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (K M_n scale : ℕ) :
    K ^ 2 * (geTwoTightVerts (V := V) (ι := ι) K M_n scale).card ≤
      4 * (Fintype.card ι).choose 2 * Fintype.card (BoxVert V ι K M_n scale) := by
  have h := card_tightVerts_sub_le K M_n scale 2 (by norm_num)
    (geTwoTightVerts (V := V) (ι := ι) K M_n scale) fun x hx ↦ by
      rcases mem_geTwoTightVerts_iff.mp hx with ⟨m, hm1, hm2⟩
      exact ⟨m, hm1, hm2⟩
  norm_num at h ⊢; exact h

/-- Boundary proportion bound `|V_0^+| ≤ (4 * choose(|ι|, 2) / K^2) * |V_0|`. -/
theorem card_geTwoTightVerts_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : 0 < K) (M_n scale : ℕ) :
    ((geTwoTightVerts (V := V) (ι := ι) K M_n scale).card : ℝ) ≤
      (4 * ((Fintype.card ι).choose 2 : ℝ)) / (K : ℝ) ^ 2 *
        (Fintype.card (BoxVert V ι K M_n scale) : ℝ) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ 2), mul_comm]
  exact_mod_cast card_geTwoTightVerts_le_nat (V := V) (ι := ι) K M_n scale

end BoundarySizeBounds

end Papers.arxiv_2512_17071
