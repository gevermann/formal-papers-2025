module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell O'Connor, Andrew Poelstra, "Formal
   Verification of the Safegcd Implementation", arXiv:2507.17956,
   https://arxiv.org/abs/2507.17956. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17956.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Rat.Defs

import Papers.arxiv_2507_17956.Safegcd
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Termination of Safegcd and Explicit 256-Bit Iteration Bound

This module formalizes the termination theory of the Bernstein–Yang safegcd algorithm from
Sections 1, 3, and 8 and Appendix B (Figure 14, line 666) of *Formal Verification of the Safegcd
Implementation* (`arXiv:2507.17956`).

## Main definitions

* `lyapunov`: a 9-state symmetric rational-polytope Lyapunov function on rescaled coordinates
  `(x, y) = ((3/4)^δ · f, (3/2)^δ · g)` with contraction factor `11 / 14` per divstep.

## Main results

* `convex_hull_termination_sound`: abstract soundness theorem for Pieter Wuille's iterated
  convex-hull termination method (Section 3).
* `lyapunov_divstep_le`: strict single-step contraction
  `lyapunov (divstep s) ≤ (11 / 14) * lyapunov s`.
* `thousand_le_lyapunov_of_ne_zero`: `1000 ≤ lyapunov s` whenever `s.f ≠ 0` and `s.g ≠ 0`.
* `divstep_terminates`: unconditional termination of `divstep` for every odd `f` and every
  `delta, g : ℤ` (Section 3).
* `divstep_terminates_744`: for all 256-bit inputs (`Odd f`, `|f| < 2^256`, `|g| < 2^256`,
  `delta = 1`), `(divstepN 744 ⟨1, f, g⟩).g = 0`, discharging `VERIFY_CHECK(++i < 12)` (`12 * 62
  = 744` divsteps) in `secp256k1_modinv64_var` (Section 8, Figure 14).
-/

public section

namespace Papers.arxiv_2507_17956

/-! ### Section 3: Abstract Convex-Hull Termination Soundness -/

/-- Vertex-to-hull propagation for affine step maps (Section 3): if a linear map `T` sends every
vertex in `S` into a convex set `H'`, then `T` maps the entire convex hull `convexHull ℚ S` into
`H'`. -/
theorem convexHull_image_subset_of_vertices
    (T : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) {S H' : Set (ℚ × ℚ)}
    (hconv : Convex ℚ H') (hvert : ∀ p ∈ S, T p ∈ H') :
    ∀ p ∈ convexHull ℚ S, T p ∈ H' := by
  have hsub : convexHull ℚ S ⊆ T ⁻¹' H' :=
    convexHull_min (fun p hp => hvert p hp) (hconv.linear_preimage T)
  intro p hp
  exact hsub hp

/-- Soundness of iterated convex-hull invariants for safegcd termination (Section 3): if a
time-indexed family of subsets `H k δ ⊆ ℚ × ℚ` covers `(s.f, s.g)` at `k = 0`, is closed
under all three affine divstep transitions on `(f, g)`, and at step `N` contains no integer lattice
point with odd `f` and `g ≠ 0`, then `(divstepN N s).g = 0`. -/
theorem convex_hull_termination_sound
    (H : ℕ → ℤ → Set (ℚ × ℚ)) (N : ℕ) (s : DivstepState)
    (hf : Odd s.f)
    (hinit : ((s.f : ℚ), (s.g : ℚ)) ∈ H 0 s.delta)
    (hstep1 : ∀ k δ f g, 0 < δ → (f, g) ∈ H k δ → (g, (g - f) / 2) ∈ H (k + 1) (1 - δ))
    (hstep2 : ∀ k δ f g, δ ≤ 0 → (f, g) ∈ H k δ → (f, (g + f) / 2) ∈ H (k + 1) (1 + δ))
    (hstep3 : ∀ k δ f g, (f, g) ∈ H k δ → (f, g / 2) ∈ H (k + 1) (1 + δ))
    (hfinal : ∀ δ (f g : ℤ), Odd f → ((f : ℚ), (g : ℚ)) ∈ H N δ → g = 0) :
    (divstepN N s).g = 0 := by
  have hmem : ∀ k, (((divstepN k s).f : ℚ), ((divstepN k s).g : ℚ)) ∈ H k (divstepN k s).delta := by
    intro k
    induction k with
    | zero => simpa using hinit
    | succ m ih =>
      rw [divstepN_succ]
      set sm := divstepN m s
      have hfm : Odd sm.f := divstepN_odd_f m hf
      by_cases hg : Odd sm.g
      · have h1 := Int.odd_iff.mp hfm
        have h2 := Int.odd_iff.mp hg
        by_cases hd : 0 < sm.delta
        · rw [divstep_of_pos_odd hd hg]
          dsimp only
          have hdiv : (((sm.g - sm.f) / 2 : ℤ) : ℚ) = ((sm.g : ℚ) - (sm.f : ℚ)) / 2 := by
            have hmul : (2 : ℤ) * ((sm.g - sm.f) / 2) = sm.g - sm.f := by omega
            have hq : (2 : ℚ) * (((sm.g - sm.f) / 2 : ℤ) : ℚ) = (sm.g : ℚ) - (sm.f : ℚ) := by
              exact_mod_cast hmul
            linarith
          rw [hdiv]
          exact hstep1 m sm.delta sm.f sm.g hd ih
        · have hdn : sm.delta ≤ 0 := by omega
          rw [divstep_of_nonpos_odd hdn hg]
          dsimp only
          have hdiv : (((sm.g + sm.f) / 2 : ℤ) : ℚ) = ((sm.g : ℚ) + (sm.f : ℚ)) / 2 := by
            have hmul : (2 : ℤ) * ((sm.g + sm.f) / 2) = sm.g + sm.f := by omega
            have hq : (2 : ℚ) * (((sm.g + sm.f) / 2 : ℤ) : ℚ) = (sm.g : ℚ) + (sm.f : ℚ) := by
              exact_mod_cast hmul
            linarith
          rw [hdiv]
          exact hstep2 m sm.delta sm.f sm.g hdn ih
      · have hev : Even sm.g := Int.not_odd_iff_even.mp hg
        have h2 := Int.even_iff.mp hev
        rw [divstep_of_even hev]
        dsimp only
        have hdiv : ((sm.g / 2 : ℤ) : ℚ) = (sm.g : ℚ) / 2 := by
          have hmul : (2 : ℤ) * (sm.g / 2) = sm.g := by omega
          have hq : (2 : ℚ) * ((sm.g / 2 : ℤ) : ℚ) = (sm.g : ℚ) := by exact_mod_cast hmul
          linarith
        rw [hdiv]
        exact hstep3 m sm.delta sm.f sm.g ih
  exact hfinal (divstepN N s).delta (divstepN N s).f (divstepN N s).g (divstepN_odd_f N hf) (hmem N)

/-! ### Explicit 9-State Rational Polytope Lyapunov Certificate -/

/-- Clamp `delta : ℤ` into the 9 Lyapunov buckets `[-4, 4]` indexed by `Fin 9`. -/
private def clampDelta (d : ℤ) : Fin 9 :=
  if d ≤ -4 then 0
  else if d = -3 then 1
  else if d = -2 then 2
  else if d = -1 then 3
  else if d = 0 then 4
  else if d = 1 then 5
  else if d = 2 then 6
  else if d = 3 then 7
  else 8

/-- Integer linear-form facets (scaled by `1000`) defining the symmetric polytope norm in each
of the 9 clamped `delta` buckets `[-4, 4]`. -/
private def facets : Fin 9 → List (ℤ × ℤ)
  | 0 => [(435, -653), (488, -566), (830, 653), (958, 601), (1037, 535)]
  | 1 => [(455, -683), (511, -592), (825, 683), (963, 628), (1049, 559)]
  | 2 => [(476, -714), (534, -618), (773, 714), (924, 656), (1023, 585)]
  | 3 => [(497, -746), (558, -646), (607, -506), (622, 746), (795, 686), (843, 288), (917, 611)]
  | 4 => [(260, 780), (472, 717), (520, -780), (583, -676), (634, -529), (639, 639),
          (731, 301), (740, 106), (749, 200)]
  | 5 => [(0, 668), (256, -750), (449, 315), (543, -815), (575, 209), (610, -706),
          (663, -553), (663, 111)]
  | 6 => [(218, -692), (382, 363), (462, -809), (489, 300), (518, -730), (564, -611), (564, 235)]
  | 7 => [(393, -737), (415, 307), (441, -676), (479, -579), (479, 260)]
  | 8 => [(334, -647), (353, 305), (375, -598), (408, -518), (408, 272)]

/-- Maximum of `|p.1 * x + p.2 * y|` over a list of integer linear forms. -/
private def listNorm : List (ℤ × ℤ) → ℚ → ℚ → ℚ
  | [], _, _ => 0
  | p :: ps, x, y => max |(p.1 : ℚ) * x + (p.2 : ℚ) * y| (listNorm ps x y)

private theorem listNorm_nonneg (ps : List (ℤ × ℤ)) (x y : ℚ) : 0 ≤ listNorm ps x y := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact le_trans ih (le_max_right _ _)

private theorem abs_le_listNorm {ps : List (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ ps) (x y : ℚ) :
    |(p.1 : ℚ) * x + (p.2 : ℚ) * y| ≤ listNorm ps x y := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [listNorm]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem listNorm_le_iff {ps : List (ℤ × ℤ)} {x y B : ℚ} :
    listNorm ps x y ≤ B ↔ 0 ≤ B ∧ ∀ p ∈ ps, |(p.1 : ℚ) * x + (p.2 : ℚ) * y| ≤ B := by
  induction ps with
  | nil => simp [listNorm]
  | cons q qs ih =>
    simp only [listNorm, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hq, hB, hqs⟩; exact ⟨hB, hq, hqs⟩
    · rintro ⟨hB, hq, hqs⟩; exact ⟨hq, hB, hqs⟩

private theorem listNorm_convex (ps : List (ℤ × ℤ)) {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x₁ y₁ x₂ y₂ : ℚ) :
    listNorm ps ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) ≤
      (1 - t) * listNorm ps x₁ y₁ + t * listNorm ps x₂ y₂ := by
  rw [listNorm_le_iff]
  refine ⟨by nlinarith [listNorm_nonneg ps x₁ y₁, listNorm_nonneg ps x₂ y₂], fun p hp => ?_⟩
  have h1 := abs_le_listNorm hp x₁ y₁
  have h2 := abs_le_listNorm hp x₂ y₂
  have hlin : (p.1 : ℚ) * ((1 - t) * x₁ + t * x₂) + (p.2 : ℚ) * ((1 - t) * y₁ + t * y₂) =
      (1 - t) * ((p.1 : ℚ) * x₁ + (p.2 : ℚ) * y₁) + t * ((p.1 : ℚ) * x₂ + (p.2 : ℚ) * y₂) := by
    ring
  rw [hlin]
  calc |(1 - t) * ((p.1 : ℚ) * x₁ + (p.2 : ℚ) * y₁) +
          t * ((p.1 : ℚ) * x₂ + (p.2 : ℚ) * y₂)|
      ≤ |(1 - t) * ((p.1 : ℚ) * x₁ + (p.2 : ℚ) * y₁)| +
        |t * ((p.1 : ℚ) * x₂ + (p.2 : ℚ) * y₂)| := abs_add_le _ _
    _ = (1 - t) * |(p.1 : ℚ) * x₁ + (p.2 : ℚ) * y₁| +
        t * |(p.1 : ℚ) * x₂ + (p.2 : ℚ) * y₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * listNorm ps x₁ y₁ + t * listNorm ps x₂ y₂ := by nlinarith

private theorem listNorm_smul (ps : List (ℤ × ℤ)) {c : ℚ} (hc : 0 ≤ c) (x y : ℚ) :
    listNorm ps (c * x) (c * y) = c * listNorm ps x y := by
  induction ps with
  | nil => simp [listNorm]
  | cons p ps ih =>
    simp only [listNorm, ih]
    have hmul : (p.1 : ℚ) * (c * x) + (p.2 : ℚ) * (c * y) =
        c * ((p.1 : ℚ) * x + (p.2 : ℚ) * y) := by ring
    rw [hmul, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

/-- Symmetric polytope norm in clamped `delta` bucket `idx`. -/
private def polyNorm (idx : Fin 9) (x y : ℚ) : ℚ :=
  listNorm (facets idx) x y

/-- The 9-state rational polytope Lyapunov function for `divstep` (scaled by `1000`). -/
def lyapunov (s : DivstepState) : ℚ :=
  polyNorm (clampDelta s.delta)
    (((3 / 4 : ℚ) ^ s.delta) * (s.f : ℚ))
    (((3 / 2 : ℚ) ^ s.delta) * (s.g : ℚ))

/-- `lyapunov s` is always nonnegative. -/
theorem lyapunov_nonneg (s : DivstepState) : 0 ≤ lyapunov s :=
  listNorm_nonneg _ _ _

/-- Pure integer checker verifying that `(a / den, b / den)` is a linear combination of two
vertices `verts[i]`, `verts[j]` with `L¹` weight at most `sNum / sDen`. -/
private def checkPairInt (sNum sDen den : ℕ) (verts : List (ℤ × ℤ))
    (a b : ℤ) (ij : ℕ × ℕ) : Bool :=
  match verts[ij.1]?, verts[ij.2]? with
  | some (u₁, v₁), some (u₂, v₂) =>
    if ij.1 == ij.2 then
      (u₁ != 0 || v₁ != 0) &&
      (a * v₁ == b * u₁) &&
      (a.natAbs * sDen ≤ sNum * u₁.natAbs * den) &&
      (b.natAbs * sDen ≤ sNum * v₁.natAbs * den)
    else
      let det : ℤ := u₁ * v₂ - u₂ * v₁
      let n₁ : ℤ := a * v₂ - b * u₂
      let n₂ : ℤ := u₁ * b - v₁ * a
      (det != 0) &&
      ((n₁.natAbs + n₂.natAbs) * sDen ≤ sNum * det.natAbs * den)
  | _, _ => false

private theorem abs_le_of_checkPairInt {sNum sDen den : ℕ} (hsDen : 0 < sDen) (hden : 0 < den)
    {verts : List (ℤ × ℤ)} {a b : ℤ} {ij : ℕ × ℕ}
    (h : checkPairInt sNum sDen den verts a b ij = true) (x y : ℚ) :
    |((a : ℚ) / (den : ℚ)) * x + ((b : ℚ) / (den : ℚ)) * y| ≤
      ((sNum : ℚ) / (sDen : ℚ)) * listNorm verts x y := by
  unfold checkPairInt at h
  cases h1 : verts[ij.1]? with
  | none => simp [h1] at h
  | some p₁ =>
    rcases p₁ with ⟨u₁, v₁⟩
    cases h2 : verts[ij.2]? with
    | none => simp [h1, h2] at h
    | some p₂ =>
      rcases p₂ with ⟨u₂, v₂⟩
      simp only [h1, h2] at h
      have hmem1 : (u₁, v₁) ∈ verts := List.mem_of_getElem? h1
      have hmem2 : (u₂, v₂) ∈ verts := List.mem_of_getElem? h2
      have hN1 : |(u₁ : ℚ) * x + (v₁ : ℚ) * y| ≤ listNorm verts x y := abs_le_listNorm hmem1 x y
      have hN2 : |(u₂ : ℚ) * x + (v₂ : ℚ) * y| ≤ listNorm verts x y := abs_le_listNorm hmem2 x y
      have hNN : 0 ≤ listNorm verts x y := listNorm_nonneg verts x y
      have hdenQ : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
      have hsDenQ : (0 : ℚ) < (sDen : ℚ) := Nat.cast_pos.mpr hsDen
      split_ifs at h with heq
      · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
          decide_eq_true_eq] at h
        obtain ⟨⟨⟨huv, hcol⟩, ha_le⟩, hb_le⟩ := h
        have hcolQ : (a : ℚ) * (v₁ : ℚ) = (b : ℚ) * (u₁ : ℚ) := by exact_mod_cast hcol
        rcases huv with hu | hv
        · have huQ : (u₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
          have hlin : ((a : ℚ) / (den : ℚ)) * x + ((b : ℚ) / (den : ℚ)) * y =
              ((a : ℚ) / ((u₁ : ℚ) * (den : ℚ))) * ((u₁ : ℚ) * x + (v₁ : ℚ) * y) := by
            field_simp [huQ, hdenQ.ne']
            calc ((a : ℚ) * x + (b : ℚ) * y) * (u₁ : ℚ)
                = (a : ℚ) * x * (u₁ : ℚ) + ((b : ℚ) * (u₁ : ℚ)) * y := by ring
              _ = (a : ℚ) * x * (u₁ : ℚ) + ((a : ℚ) * (v₁ : ℚ)) * y := by rw [← hcolQ]
              _ = (a : ℚ) * (x * (u₁ : ℚ) + y * (v₁ : ℚ)) := by ring
          have hc_le : |(a : ℚ) / ((u₁ : ℚ) * (den : ℚ))| ≤ (sNum : ℚ) / (sDen : ℚ) := by
            rw [abs_div, abs_mul, abs_of_pos hdenQ, div_le_div_iff₀
              (mul_pos (abs_pos.mpr huQ) hdenQ) hsDenQ]
            have hq : ((a.natAbs * sDen : ℕ) : ℚ) ≤ ((sNum * u₁.natAbs * den : ℕ) : ℚ) :=
              Nat.cast_le.mpr ha_le
            push_cast at hq
            have hca : |(a : ℚ)| = (a.natAbs : ℚ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            have hcu : |(u₁ : ℚ)| = (u₁.natAbs : ℚ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hca, hcu]; linarith
          rw [hlin, abs_mul]
          calc |(a : ℚ) / ((u₁ : ℚ) * (den : ℚ))| * |(u₁ : ℚ) * x + (v₁ : ℚ) * y|
              ≤ ((sNum : ℚ) / (sDen : ℚ)) * |(u₁ : ℚ) * x + (v₁ : ℚ) * y| :=
                mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
            _ ≤ ((sNum : ℚ) / (sDen : ℚ)) * listNorm verts x y :=
                mul_le_mul_of_nonneg_left hN1 (div_nonneg (Nat.cast_nonneg _) hsDenQ.le)
        · have hvQ : (v₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
          have hlin : ((a : ℚ) / (den : ℚ)) * x + ((b : ℚ) / (den : ℚ)) * y =
              ((b : ℚ) / ((v₁ : ℚ) * (den : ℚ))) * ((u₁ : ℚ) * x + (v₁ : ℚ) * y) := by
            field_simp [hvQ, hdenQ.ne']
            calc ((a : ℚ) * x + (b : ℚ) * y) * (v₁ : ℚ)
                = ((a : ℚ) * (v₁ : ℚ)) * x + (b : ℚ) * y * (v₁ : ℚ) := by ring
              _ = ((b : ℚ) * (u₁ : ℚ)) * x + (b : ℚ) * y * (v₁ : ℚ) := by rw [hcolQ]
              _ = (b : ℚ) * (x * (u₁ : ℚ) + y * (v₁ : ℚ)) := by ring
          have hc_le : |(b : ℚ) / ((v₁ : ℚ) * (den : ℚ))| ≤ (sNum : ℚ) / (sDen : ℚ) := by
            rw [abs_div, abs_mul, abs_of_pos hdenQ, div_le_div_iff₀
              (mul_pos (abs_pos.mpr hvQ) hdenQ) hsDenQ]
            have hq : ((b.natAbs * sDen : ℕ) : ℚ) ≤ ((sNum * v₁.natAbs * den : ℕ) : ℚ) :=
              Nat.cast_le.mpr hb_le
            push_cast at hq
            have hcb : |(b : ℚ)| = (b.natAbs : ℚ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            have hcv : |(v₁ : ℚ)| = (v₁.natAbs : ℚ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hcb, hcv]; linarith
          rw [hlin, abs_mul]
          calc |(b : ℚ) / ((v₁ : ℚ) * (den : ℚ))| * |(u₁ : ℚ) * x + (v₁ : ℚ) * y|
              ≤ ((sNum : ℚ) / (sDen : ℚ)) * |(u₁ : ℚ) * x + (v₁ : ℚ) * y| :=
                mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
            _ ≤ ((sNum : ℚ) / (sDen : ℚ)) * listNorm verts x y :=
                mul_le_mul_of_nonneg_left hN1 (div_nonneg (Nat.cast_nonneg _) hsDenQ.le)
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
        obtain ⟨hdet, hsum⟩ := h
        set det : ℤ := u₁ * v₂ - u₂ * v₁
        set n₁ : ℤ := a * v₂ - b * u₂
        set n₂ : ℤ := u₁ * b - v₁ * a
        have hdetQ : (det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
        have hlin : ((a : ℚ) / (den : ℚ)) * x + ((b : ℚ) / (den : ℚ)) * y =
            ((n₁ : ℚ) / ((det : ℚ) * (den : ℚ))) * ((u₁ : ℚ) * x + (v₁ : ℚ) * y) +
            ((n₂ : ℚ) / ((det : ℚ) * (den : ℚ))) * ((u₂ : ℚ) * x + (v₂ : ℚ) * y) := by
          have hd : (det : ℚ) = (u₁ : ℚ) * (v₂ : ℚ) - (u₂ : ℚ) * (v₁ : ℚ) := by
            simp [det]
          have hn1 : (n₁ : ℚ) = (a : ℚ) * (v₂ : ℚ) - (b : ℚ) * (u₂ : ℚ) := by
            simp [n₁]
          have hn2 : (n₂ : ℚ) = (u₁ : ℚ) * (b : ℚ) - (v₁ : ℚ) * (a : ℚ) := by
            simp [n₂]
          field_simp [hdetQ, hdenQ.ne']
          rw [hd, hn1, hn2]; ring
        have hsumQ : |(n₁ : ℚ) / ((det : ℚ) * (den : ℚ))| +
            |(n₂ : ℚ) / ((det : ℚ) * (den : ℚ))| ≤ (sNum : ℚ) / (sDen : ℚ) := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos hdenQ, ← add_div,
            div_le_div_iff₀ (mul_pos (abs_pos.mpr hdetQ) hdenQ) hsDenQ]
          have hq : (((n₁.natAbs + n₂.natAbs) * sDen : ℕ) : ℚ) ≤
              ((sNum * det.natAbs * den : ℕ) : ℚ) := Nat.cast_le.mpr hsum
          push_cast at hq
          have hc1 : |(n₁ : ℚ)| = (n₁.natAbs : ℚ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          have hc2 : |(n₂ : ℚ)| = (n₂.natAbs : ℚ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          have hcd : |(det : ℚ)| = (det.natAbs : ℚ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          rw [hc1, hc2, hcd]; linarith
        rw [hlin]
        calc |((n₁ : ℚ) / ((det : ℚ) * (den : ℚ))) * ((u₁ : ℚ) * x + (v₁ : ℚ) * y) +
                ((n₂ : ℚ) / ((det : ℚ) * (den : ℚ))) * ((u₂ : ℚ) * x + (v₂ : ℚ) * y)|
            ≤ |((n₁ : ℚ) / ((det : ℚ) * (den : ℚ))) * ((u₁ : ℚ) * x + (v₁ : ℚ) * y)| +
              |((n₂ : ℚ) / ((det : ℚ) * (den : ℚ))) * ((u₂ : ℚ) * x + (v₂ : ℚ) * y)| :=
              abs_add_le _ _
          _ = |(n₁ : ℚ) / ((det : ℚ) * (den : ℚ))| * |(u₁ : ℚ) * x + (v₁ : ℚ) * y| +
              |(n₂ : ℚ) / ((det : ℚ) * (den : ℚ))| * |(u₂ : ℚ) * x + (v₂ : ℚ) * y| := by
              rw [abs_mul, abs_mul]
          _ ≤ |(n₁ : ℚ) / ((det : ℚ) * (den : ℚ))| * listNorm verts x y +
              |(n₂ : ℚ) / ((det : ℚ) * (den : ℚ))| * listNorm verts x y := by
              gcongr
          _ = (|(n₁ : ℚ) / ((det : ℚ) * (den : ℚ))| +
                |(n₂ : ℚ) / ((det : ℚ) * (den : ℚ))|) * listNorm verts x y := by ring
          _ ≤ ((sNum : ℚ) / (sDen : ℚ)) * listNorm verts x y :=
              mul_le_mul_of_nonneg_right hsumQ hNN

/-- Check an entire target facet list against an integer-scaled matrix `(n11, n12, n21, n22) / den`
using explicit 2-vertex witnesses. -/
private def checkMatrixList (den : ℕ) (n11 n12 n21 n22 : ℤ) (src : List (ℤ × ℤ)) :
    List (ℤ × ℤ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | (a, b) :: tgt, ij :: ws =>
    checkPairInt 11 14 den src (a * n11 + b * n21) (a * n12 + b * n22) ij &&
    checkMatrixList den n11 n12 n21 n22 src tgt ws
  | _, _ => false

private theorem listNorm_matrix_le {den : ℕ} (hden : 0 < den) {n11 n12 n21 n22 : ℤ}
    {src tgt : List (ℤ × ℤ)} {ws : List (ℕ × ℕ)}
    (h : checkMatrixList den n11 n12 n21 n22 src tgt ws = true) (x y : ℚ) :
    listNorm tgt (((n11 : ℚ) / (den : ℚ)) * x + ((n12 : ℚ) / (den : ℚ)) * y)
      (((n21 : ℚ) / (den : ℚ)) * x + ((n22 : ℚ) / (den : ℚ)) * y) ≤
      (11 / 14 : ℚ) * listNorm src x y := by
  induction tgt generalizing ws with
  | nil =>
    cases ws with
    | nil =>
      simp only [listNorm]
      exact mul_nonneg (by norm_num) (listNorm_nonneg src x y)
    | cons _ _ => simp [checkMatrixList] at h
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    cases ws with
    | nil => simp [checkMatrixList] at h
    | cons ij ws' =>
      simp only [checkMatrixList, Bool.and_eq_true] at h
      obtain ⟨hhead, htail⟩ := h
      simp only [listNorm, max_le_iff]
      refine ⟨?_, ih htail⟩
      have hrow := abs_le_of_checkPairInt (by norm_num : 0 < 14) hden hhead x y
      have hrew : (a : ℚ) * (((n11 : ℚ) / (den : ℚ)) * x + ((n12 : ℚ) / (den : ℚ)) * y) +
          (b : ℚ) * (((n21 : ℚ) / (den : ℚ)) * x + ((n22 : ℚ) / (den : ℚ)) * y) =
          (((a * n11 + b * n21 : ℤ) : ℚ) / (den : ℚ)) * x +
          (((a * n12 + b * n22 : ℤ) : ℚ) / (den : ℚ)) * y := by
        push_cast; ring
      rw [hrew]
      simpa using hrow

/-- All 23 exact transition-matrix checks for the 9-state polytope certificate. -/
private def checkAllTransitions : Bool :=
  checkMatrixList 4 3 0 0 3 (facets 0) (facets 1) [(0, 1), (1, 2), (0, 2), (0, 3), (0, 4)] &&
  checkMatrixList 4 3 0 0 3 (facets 0) (facets 0) [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] &&
  checkMatrixList 64 48 0 3 48 (facets 0) (facets 1) [(0, 2), (0, 1), (0, 2), (0, 3), (0, 4)] &&
  checkMatrixList 64 48 0 3 48 (facets 0) (facets 0) [(0, 2), (0, 1), (2, 3), (2, 4), (0, 4)] &&
  checkMatrixList 4 3 0 0 3 (facets 1) (facets 2) [(0, 1), (1, 2), (0, 2), (0, 3), (0, 4)] &&
  checkMatrixList 32 24 0 3 24 (facets 1) (facets 2) [(0, 2), (0, 1), (0, 2), (0, 3), (0, 4)] &&
  checkMatrixList 4 3 0 0 3 (facets 2) (facets 3)
    [(0, 2), (0, 1), (1, 4), (0, 2), (0, 2), (0, 4), (0, 3)] &&
  checkMatrixList 16 12 0 3 12 (facets 2) (facets 3)
    [(0, 2), (0, 2), (0, 2), (0, 2), (0, 3), (0, 4), (0, 4)] &&
  checkMatrixList 4 3 0 0 3 (facets 3) (facets 4)
    [(0, 3), (0, 3), (0, 1), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 5)] &&
  checkMatrixList 8 6 0 3 6 (facets 3) (facets 4)
    [(0, 3), (0, 4), (0, 3), (0, 3), (0, 1), (0, 6), (0, 5), (0, 5), (0, 5)] &&
  checkMatrixList 4 3 0 0 3 (facets 4) (facets 5)
    [(0, 2), (0, 2), (0, 6), (0, 2), (0, 6), (0, 3), (0, 4), (0, 7)] &&
  checkMatrixList 4 3 0 3 3 (facets 4) (facets 5)
    [(0, 5), (1, 2), (0, 6), (0, 1), (0, 8), (0, 2), (0, 2), (0, 7)] &&
  checkMatrixList 4 3 0 0 3 (facets 5) (facets 6)
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 3), (0, 5), (0, 4)] &&
  checkMatrixList 3 0 2 (-2) 1 (facets 5) (facets 4)
    [(0, 6), (0, 5), (0, 7), (0, 4), (2, 3), (0, 3), (0, 1), (0, 1), (0, 1)] &&
  checkMatrixList 4 3 0 0 3 (facets 6) (facets 7) [(0, 2), (0, 3), (0, 4), (0, 5), (0, 3)] &&
  checkMatrixList 27 0 16 (-16) 4 (facets 6) (facets 3)
    [(0, 6), (0, 3), (0, 1), (0, 5), (0, 4), (0, 1), (0, 2)] &&
  checkMatrixList 4 3 0 0 3 (facets 7) (facets 8) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] &&
  checkMatrixList 243 0 128 (-128) 16 (facets 7) (facets 2)
    [(0, 4), (0, 1), (1, 3), (0, 2), (0, 1)] &&
  checkMatrixList 4 3 0 0 3 (facets 8) (facets 8) [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] &&
  checkMatrixList 2187 0 1024 (-1024) 64 (facets 8) (facets 0)
    [(0, 4), (0, 1), (0, 3), (0, 2), (0, 1)] &&
  checkMatrixList 2187 0 1024 (-1024) 0 (facets 8) (facets 0)
    [(0, 4), (0, 1), (0, 3), (0, 2), (0, 1)] &&
  checkMatrixList 2187 0 1024 (-1024) 64 (facets 8) (facets 1)
    [(3, 4), (0, 4), (0, 3), (0, 2), (0, 1)] &&
  checkMatrixList 2187 0 1024 (-1024) 0 (facets 8) (facets 1)
    [(0, 4), (0, 1), (3, 4), (0, 3), (0, 1)]

private theorem checkAllTransitions_eq_true : checkAllTransitions = true := by decide

/-- All 10 endpoint lower-bound seed checks (`1000 ≤ polyNorm` when `f ≠ 0, g ≠ 0`). -/
private def checkAllSeeds : Bool :=
  checkPairInt 1 1 256 (facets 0) 81000 0 (0, 2) &&
  checkPairInt 1 1 64 (facets 1) 27000 0 (0, 2) &&
  checkPairInt 1 1 16 (facets 2) 9000 0 (0, 2) &&
  checkPairInt 1 1 4 (facets 3) 3000 0 (1, 5) &&
  checkPairInt 1 1 1 (facets 4) 500 500 (0, 5) &&
  checkPairInt 1 1 1 (facets 4) 500 (-500) (0, 3) &&
  checkPairInt 1 1 3 (facets 5) 0 2000 (0, 0) &&
  checkPairInt 1 1 9 (facets 6) 0 4000 (0, 1) &&
  checkPairInt 1 1 27 (facets 7) 0 8000 (0, 1) &&
  checkPairInt 1 1 81 (facets 8) 0 16000 (0, 1)

private theorem checkAllSeeds_eq_true : checkAllSeeds = true := by decide

private theorem zpow_add_one_rat {q : ℚ} (hq : q ≠ 0) (d : ℤ) : q ^ (d + 1) = q * q ^ d := by
  rw [zpow_add_one₀ hq, mul_comm]

private theorem zpow_one_sub_rat {q : ℚ} (hq : q ≠ 0) (d : ℤ) :
    q ^ (1 - d) = q * (q ^ d)⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_one, zpow_neg]

private theorem polyNorm_T3 (d : ℤ) (x y : ℚ) :
    polyNorm (clampDelta (d + 1)) ((3 / 4 : ℚ) * x) ((3 / 4 : ℚ) * y) ≤
      (11 / 14 : ℚ) * polyNorm (clampDelta d) x y := by
  have hAll := checkAllTransitions_eq_true
  simp only [checkAllTransitions, Bool.and_eq_true] at hAll
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, _⟩, _⟩, h4⟩, _⟩, h6⟩, _⟩, h8⟩, _⟩,
    h10⟩, _⟩, h12⟩, _⟩, h14⟩, _⟩, h16⟩, _⟩, h18⟩, _⟩, _⟩, _⟩, _⟩ := hAll
  have hcast : ∀ {idx idxn : Fin 9} {ws : List (ℕ × ℕ)},
      checkMatrixList 4 3 0 0 3 (facets idx) (facets idxn) ws = true →
      polyNorm idxn ((3 / 4 : ℚ) * x) ((3 / 4 : ℚ) * y) ≤ (11 / 14 : ℚ) * polyNorm idx x y := by
    intro idx idxn ws hc
    simpa [polyNorm] using listNorm_matrix_le (by norm_num : 0 < 4) hc x y
  by_cases hd : d ≤ -5
  · have hc1 : clampDelta d = 0 := by simp [clampDelta, show d ≤ -4 by omega]
    have hc2 : clampDelta (d + 1) = 0 := by simp [clampDelta, show d + 1 ≤ -4 by omega]
    rw [hc1, hc2]; exact hcast h1
  · by_cases hd4 : d = -4
    · subst hd4; exact hcast h0
    · by_cases hd3 : d = -3
      · subst hd3; exact hcast h4
      · by_cases hd2 : d = -2
        · subst hd2; exact hcast h6
        · by_cases hd1 : d = -1
          · subst hd1; exact hcast h8
          · by_cases hd0 : d = 0
            · subst hd0; exact hcast h10
            · by_cases hdp1 : d = 1
              · subst hdp1; exact hcast h12
              · by_cases hdp2 : d = 2
                · subst hdp2; exact hcast h14
                · by_cases hdp3 : d = 3
                  · subst hdp3; exact hcast h16
                  · have hc1 : clampDelta d = 8 := by
                      unfold clampDelta; split_ifs <;> omega
                    have hc2 : clampDelta (d + 1) = 8 := by
                      unfold clampDelta; split_ifs <;> omega
                    rw [hc1, hc2]; exact hcast h18

private theorem polyNorm_T2 {d : ℤ} (hd0 : d ≤ 0) (x y : ℚ) :
    polyNorm (clampDelta (d + 1)) ((3 / 4 : ℚ) * x)
      ((3 / 4 : ℚ) * y + (3 / 4 : ℚ) * (2 : ℚ) ^ d * x) ≤
      (11 / 14 : ℚ) * polyNorm (clampDelta d) x y := by
  have hAll := checkAllTransitions_eq_true
  simp only [checkAllTransitions, Bool.and_eq_true] at hAll
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩, h5⟩, _⟩, h7⟩, _⟩, h9⟩,
    _⟩, h11⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hAll
  by_cases h4 : d ≤ -4
  · have hc1 : clampDelta d = 0 := by simp [clampDelta, h4]
    rw [hc1]
    set t : ℚ := (2 : ℚ) ^ (d + 4)
    have ht0 : 0 ≤ t := zpow_nonneg (by norm_num) _
    have ht1 : t ≤ 1 := by
      have hle : d + 4 ≤ 0 := by omega
      have h1' : (2 : ℚ) ^ (d + 4) ≤ (2 : ℚ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle
      simpa only [zpow_zero] using h1'
    have hpow : (2 : ℚ) ^ d = t / 16 := by
      have hadd : (2 : ℚ) ^ (d + 4) = (2 : ℚ) ^ d * (2 : ℚ) ^ (4 : ℤ) :=
        zpow_add₀ (by norm_num) d 4
      have h16 : (2 : ℚ) ^ (4 : ℤ) = 16 := by norm_num
      rw [h16] at hadd
      linarith
    have hcombX : (3 / 4 : ℚ) * x =
        (1 - t) * ((3 / 4 : ℚ) * x) + t * ((48 / 64 : ℚ) * x) := by ring
    have hcombY : (3 / 4 : ℚ) * y + (3 / 4 : ℚ) * (2 : ℚ) ^ d * x =
        (1 - t) * ((3 / 4 : ℚ) * y) + t * ((3 / 64 : ℚ) * x + (48 / 64 : ℚ) * y) := by
      rw [hpow]; ring
    rw [hcombX, hcombY]
    have hcv := listNorm_convex (facets (clampDelta (d + 1))) ht0 ht1
      ((3 / 4 : ℚ) * x) ((3 / 4 : ℚ) * y)
      ((48 / 64 : ℚ) * x) ((3 / 64 : ℚ) * x + (48 / 64 : ℚ) * y)
    have hb1 : polyNorm (clampDelta (d + 1)) ((3 / 4 : ℚ) * x) ((3 / 4 : ℚ) * y) ≤
        (11 / 14 : ℚ) * polyNorm 0 x y := by
      rw [← hc1]; exact polyNorm_T3 d x y
    have hb2 : polyNorm (clampDelta (d + 1)) ((48 / 64 : ℚ) * x)
        ((3 / 64 : ℚ) * x + (48 / 64 : ℚ) * y) ≤ (11 / 14 : ℚ) * polyNorm 0 x y := by
      by_cases hd5 : d ≤ -5
      · have hc2 : clampDelta (d + 1) = 0 := by simp [clampDelta, show d + 1 ≤ -4 by omega]
        rw [hc2]
        simpa [polyNorm] using listNorm_matrix_le (by norm_num : 0 < 64) h3 x y
      · have hdeq : d = -4 := by omega
        subst hdeq
        simpa [polyNorm, clampDelta] using listNorm_matrix_le (by norm_num : 0 < 64) h2 x y
    change listNorm (facets (clampDelta (d + 1))) _ _ ≤ _
    calc listNorm (facets (clampDelta (d + 1))) _ _
        ≤ (1 - t) * polyNorm (clampDelta (d + 1)) ((3 / 4 : ℚ) * x) ((3 / 4 : ℚ) * y) +
          t * polyNorm (clampDelta (d + 1)) ((48 / 64 : ℚ) * x)
            ((3 / 64 : ℚ) * x + (48 / 64 : ℚ) * y) := hcv
      _ ≤ (1 - t) * ((11 / 14 : ℚ) * polyNorm 0 x y) +
          t * ((11 / 14 : ℚ) * polyNorm 0 x y) := by nlinarith
      _ = (11 / 14 : ℚ) * polyNorm 0 x y := by ring
  · by_cases hd3 : d = -3
    · subst hd3
      have hm := listNorm_matrix_le (by norm_num : 0 < 32) h5 x y
      have hX : (3 / 4 : ℚ) * x =
          ((24 : ℤ) : ℚ) / (32 : ℕ) * x + ((0 : ℤ) : ℚ) / (32 : ℕ) * y := by norm_num
      have hY : (3 / 4 : ℚ) * y + (3 / 4 : ℚ) * (2 : ℚ) ^ (-3 : ℤ) * x =
          ((3 : ℤ) : ℚ) / (32 : ℕ) * x + ((24 : ℤ) : ℚ) / (32 : ℕ) * y := by norm_num; ring
      rw [hX, hY]; exact hm
    · by_cases hd2 : d = -2
      · subst hd2
        have hm := listNorm_matrix_le (by norm_num : 0 < 16) h7 x y
        have hX : (3 / 4 : ℚ) * x =
            ((12 : ℤ) : ℚ) / (16 : ℕ) * x + ((0 : ℤ) : ℚ) / (16 : ℕ) * y := by norm_num
        have hY : (3 / 4 : ℚ) * y + (3 / 4 : ℚ) * (2 : ℚ) ^ (-2 : ℤ) * x =
            ((3 : ℤ) : ℚ) / (16 : ℕ) * x + ((12 : ℤ) : ℚ) / (16 : ℕ) * y := by norm_num; ring
        rw [hX, hY]; exact hm
      · by_cases hd1 : d = -1
        · subst hd1
          have hm := listNorm_matrix_le (by norm_num : 0 < 8) h9 x y
          have hX : (3 / 4 : ℚ) * x =
              ((6 : ℤ) : ℚ) / (8 : ℕ) * x + ((0 : ℤ) : ℚ) / (8 : ℕ) * y := by norm_num
          have hY : (3 / 4 : ℚ) * y + (3 / 4 : ℚ) * (2 : ℚ) ^ (-1 : ℤ) * x =
              ((3 : ℤ) : ℚ) / (8 : ℕ) * x + ((6 : ℤ) : ℚ) / (8 : ℕ) * y := by norm_num; ring
          rw [hX, hY]; exact hm
        · have hd0' : d = 0 := by omega
          subst hd0'
          have hm := listNorm_matrix_le (by norm_num : 0 < 4) h11 x y
          have hX : (3 / 4 : ℚ) * x =
              ((3 : ℤ) : ℚ) / (4 : ℕ) * x + ((0 : ℤ) : ℚ) / (4 : ℕ) * y := by norm_num
          have hY : (3 / 4 : ℚ) * y + (3 / 4 : ℚ) * (2 : ℚ) ^ (0 : ℤ) * x =
              ((3 : ℤ) : ℚ) / (4 : ℕ) * x + ((3 : ℤ) : ℚ) / (4 : ℕ) * y := by norm_num; ring
          rw [hX, hY]; exact hm

private theorem polyNorm_T1 {d : ℤ} (hd1 : 0 < d) (x y : ℚ) :
    polyNorm (clampDelta (1 - d))
      ((3 / 4 : ℚ) * (8 / 9 : ℚ) ^ d * y)
      ((3 / 4 : ℚ) * (4 / 9 : ℚ) ^ d * y - (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ d * x) ≤
      (11 / 14 : ℚ) * polyNorm (clampDelta d) x y := by
  have hAll := checkAllTransitions_eq_true
  simp only [checkAllTransitions, Bool.and_eq_true] at hAll
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, h13⟩, _⟩, h15⟩, _⟩, h17⟩, _⟩, h19⟩, h20⟩, h21⟩, h22⟩ := hAll
  by_cases h1 : d = 1
  · subst h1
    have hm := listNorm_matrix_le (by norm_num : 0 < 3) h13 x y
    have hX : (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ (1 : ℤ) * y =
        ((0 : ℤ) : ℚ) / (3 : ℕ) * x + ((2 : ℤ) : ℚ) / (3 : ℕ) * y := by norm_num
    have hY : (3 / 4 : ℚ) * (4 / 9 : ℚ) ^ (1 : ℤ) * y - (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ (1 : ℤ) * x =
        ((-2 : ℤ) : ℚ) / (3 : ℕ) * x + ((1 : ℤ) : ℚ) / (3 : ℕ) * y := by norm_num; ring
    rw [hX, hY]; exact hm
  · by_cases h2 : d = 2
    · subst h2
      have hm := listNorm_matrix_le (by norm_num : 0 < 27) h15 x y
      have hX : (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ (2 : ℤ) * y =
          ((0 : ℤ) : ℚ) / (27 : ℕ) * x + ((16 : ℤ) : ℚ) / (27 : ℕ) * y := by norm_num
      have hY : (3 / 4 : ℚ) * (4 / 9 : ℚ) ^ (2 : ℤ) * y -
          (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ (2 : ℤ) * x =
          ((-16 : ℤ) : ℚ) / (27 : ℕ) * x + ((4 : ℤ) : ℚ) / (27 : ℕ) * y := by norm_num; ring
      rw [hX, hY]; exact hm
    · by_cases h3 : d = 3
      · subst h3
        have hm := listNorm_matrix_le (by norm_num : 0 < 243) h17 x y
        have hX : (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ (3 : ℤ) * y =
            ((0 : ℤ) : ℚ) / (243 : ℕ) * x + ((128 : ℤ) : ℚ) / (243 : ℕ) * y := by norm_num
        have hY : (3 / 4 : ℚ) * (4 / 9 : ℚ) ^ (3 : ℤ) * y -
            (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ (3 : ℤ) * x =
            ((-128 : ℤ) : ℚ) / (243 : ℕ) * x + ((16 : ℤ) : ℚ) / (243 : ℕ) * y := by norm_num; ring
        rw [hX, hY]; exact hm
      · have hge4 : 4 ≤ d := by omega
        have hc1 : clampDelta d = 8 := by unfold clampDelta; split_ifs <;> omega
        rw [hc1]
        set k : ℕ := (d - 4).toNat
        have hdk : d = (k : ℤ) + 4 := by omega
        set u : ℚ := (8 / 9 : ℚ) ^ k
        set v : ℚ := (4 / 9 : ℚ) ^ k
        have hu0 : 0 ≤ u := by positivity
        have hv0 : 0 ≤ v := by positivity
        have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hvu : v ≤ u := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hpow8 : (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ d = u * (1024 / 2187 : ℚ) := by
          rw [hdk, zpow_add₀ (by norm_num), zpow_natCast]
          have h4 : (8 / 9 : ℚ) ^ (4 : ℤ) = 4096 / 6561 := by norm_num
          rw [h4]; ring
        have hpow4 : (3 / 4 : ℚ) * (4 / 9 : ℚ) ^ d = v * (64 / 2187 : ℚ) := by
          rw [hdk, zpow_add₀ (by norm_num), zpow_natCast]
          have h4 : (4 / 9 : ℚ) ^ (4 : ℤ) = 256 / 6561 := by norm_num
          rw [h4]; ring
        have hbB : polyNorm (clampDelta (1 - d))
            ((1024 / 2187 : ℚ) * y)
            ((-1024 / 2187 : ℚ) * x + (64 / 2187 : ℚ) * y) ≤
            (11 / 14 : ℚ) * polyNorm 8 x y := by
          by_cases hd4 : d = 4
          · subst hd4
            simpa [polyNorm, clampDelta] using listNorm_matrix_le (by norm_num : 0 < 2187) h21 x y
          · have hc2 : clampDelta (1 - d) = 0 := by simp [clampDelta, show 1 - d ≤ -4 by omega]
            rw [hc2]
            simpa [polyNorm] using listNorm_matrix_le (by norm_num : 0 < 2187) h19 x y
        have hbA : polyNorm (clampDelta (1 - d))
            ((1024 / 2187 : ℚ) * y)
            ((-1024 / 2187 : ℚ) * x) ≤
            (11 / 14 : ℚ) * polyNorm 8 x y := by
          by_cases hd4 : d = 4
          · subst hd4
            simpa [polyNorm, clampDelta] using listNorm_matrix_le (by norm_num : 0 < 2187) h22 x y
          · have hc2 : clampDelta (1 - d) = 0 := by simp [clampDelta, show 1 - d ≤ -4 by omega]
            rw [hc2]
            simpa [polyNorm] using listNorm_matrix_le (by norm_num : 0 < 2187) h20 x y
        -- Express `(x', y')` as `u * ((1 - v/u) * A + (v/u) * B)` via `listNorm_le_iff`.
        rw [polyNorm, listNorm_le_iff]
        refine ⟨mul_nonneg (by norm_num) (listNorm_nonneg _ _ _), fun p hp => ?_⟩
        have hpA : |(p.1 : ℚ) * ((1024 / 2187 : ℚ) * y) +
            (p.2 : ℚ) * ((-1024 / 2187 : ℚ) * x)| ≤ (11 / 14 : ℚ) * polyNorm 8 x y :=
          le_trans (abs_le_listNorm hp _ _) hbA
        have hpB : |(p.1 : ℚ) * ((1024 / 2187 : ℚ) * y) +
            (p.2 : ℚ) * ((-1024 / 2187 : ℚ) * x + (64 / 2187 : ℚ) * y)| ≤
            (11 / 14 : ℚ) * polyNorm 8 x y :=
          le_trans (abs_le_listNorm hp _ _) hbB
        set valA : ℚ := (p.1 : ℚ) * ((1024 / 2187 : ℚ) * y) +
          (p.2 : ℚ) * ((-1024 / 2187 : ℚ) * x)
        set valB : ℚ := (p.1 : ℚ) * ((1024 / 2187 : ℚ) * y) +
          (p.2 : ℚ) * ((-1024 / 2187 : ℚ) * x + (64 / 2187 : ℚ) * y)
        have hlin : (p.1 : ℚ) * ((3 / 4 : ℚ) * (8 / 9 : ℚ) ^ d * y) +
            (p.2 : ℚ) * ((3 / 4 : ℚ) * (4 / 9 : ℚ) ^ d * y - (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ d * x) =
            (u - v) * valA + v * valB := by
          dsimp only [valA, valB]; rw [hpow8, hpow4]; ring
        rw [hlin]
        have hNN : 0 ≤ polyNorm 8 x y := listNorm_nonneg _ _ _
        calc |(u - v) * valA + v * valB|
            ≤ |(u - v) * valA| + |v * valB| := abs_add_le _ _
          _ = (u - v) * |valA| + v * |valB| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hv0]
          _ ≤ (u - v) * ((11 / 14 : ℚ) * polyNorm 8 x y) +
              v * ((11 / 14 : ℚ) * polyNorm 8 x y) := by nlinarith
          _ = u * ((11 / 14 : ℚ) * polyNorm 8 x y) := by ring
          _ ≤ 1 * ((11 / 14 : ℚ) * polyNorm 8 x y) := by nlinarith
          _ = (11 / 14 : ℚ) * polyNorm 8 x y := one_mul _

/-- Strict single-step Lyapunov contraction: every `divstep` shrinks `lyapunov` by at least
`11 / 14`. -/
theorem lyapunov_divstep_le {s : DivstepState} (hf : Odd s.f) :
    lyapunov (divstep s) ≤ (11 / 14 : ℚ) * lyapunov s := by
  set x : ℚ := (3 / 4 : ℚ) ^ s.delta * (s.f : ℚ)
  set y : ℚ := (3 / 2 : ℚ) ^ s.delta * (s.g : ℚ)
  have hA : (3 / 4 : ℚ) ≠ 0 := by norm_num
  have hB : (3 / 2 : ℚ) ≠ 0 := by norm_num
  by_cases hg : Odd s.g
  · have h1 := Int.odd_iff.mp hf
    have h2 := Int.odd_iff.mp hg
    by_cases hd : 0 < s.delta
    · rw [divstep_of_pos_odd hd hg]
      have hdiv : (((s.g - s.f) / 2 : ℤ) : ℚ) = ((s.g : ℚ) - (s.f : ℚ)) / 2 := by
        have hmul : (2 : ℤ) * ((s.g - s.f) / 2) = s.g - s.f := by omega
        have hq : (2 : ℚ) * (((s.g - s.f) / 2 : ℤ) : ℚ) = (s.g : ℚ) - (s.f : ℚ) := by
          exact_mod_cast hmul
        linarith
      have hAB : (8 / 9 : ℚ) ^ s.delta =
          ((3 / 4 : ℚ) ^ s.delta)⁻¹ * ((3 / 2 : ℚ) ^ s.delta)⁻¹ := by
        rw [← mul_inv, ← mul_zpow, ← inv_zpow]; norm_num
      have hBB : (4 / 9 : ℚ) ^ s.delta =
          ((3 / 2 : ℚ) ^ s.delta)⁻¹ * ((3 / 2 : ℚ) ^ s.delta)⁻¹ := by
        rw [← mul_inv, ← mul_zpow, ← inv_zpow]; norm_num
      have hX : (3 / 4 : ℚ) ^ (1 - s.delta) * (s.g : ℚ) =
          (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ s.delta * y := by
        rw [zpow_one_sub_rat hA, hAB]
        have hBne : (3 / 2 : ℚ) ^ s.delta ≠ 0 := zpow_ne_zero s.delta hB
        dsimp only [y]; field_simp [hBne]
      have hY : (3 / 2 : ℚ) ^ (1 - s.delta) * (((s.g - s.f) / 2 : ℤ) : ℚ) =
          (3 / 4 : ℚ) * (4 / 9 : ℚ) ^ s.delta * y -
          (3 / 4 : ℚ) * (8 / 9 : ℚ) ^ s.delta * x := by
        rw [hdiv, zpow_one_sub_rat hB, hAB, hBB]
        have hAne : (3 / 4 : ℚ) ^ s.delta ≠ 0 := zpow_ne_zero s.delta hA
        have hBne : (3 / 2 : ℚ) ^ s.delta ≠ 0 := zpow_ne_zero s.delta hB
        dsimp only [x, y]; field_simp [hAne, hBne]; ring
      change polyNorm (clampDelta (1 - s.delta)) _ _ ≤ _
      rw [hX, hY]
      exact polyNorm_T1 hd x y
    · have hdn : s.delta ≤ 0 := by omega
      rw [divstep_of_nonpos_odd hdn hg]
      have hdiv : (((s.g + s.f) / 2 : ℤ) : ℚ) = ((s.g : ℚ) + (s.f : ℚ)) / 2 := by
        have hmul : (2 : ℤ) * ((s.g + s.f) / 2) = s.g + s.f := by omega
        have hq : (2 : ℚ) * (((s.g + s.f) / 2 : ℤ) : ℚ) = (s.g : ℚ) + (s.f : ℚ) := by
          exact_mod_cast hmul
        linarith
      have hX : (3 / 4 : ℚ) ^ (1 + s.delta) * (s.f : ℚ) = (3 / 4 : ℚ) * x := by
        rw [add_comm, zpow_add_one_rat hA]; dsimp only [x]; ring
      have hY : (3 / 2 : ℚ) ^ (1 + s.delta) * (((s.g + s.f) / 2 : ℤ) : ℚ) =
          (3 / 4 : ℚ) * y + (3 / 4 : ℚ) * (2 : ℚ) ^ s.delta * x := by
        rw [hdiv, add_comm, zpow_add_one_rat hB]
        have hBA : (3 / 2 : ℚ) ^ s.delta = (2 : ℚ) ^ s.delta * (3 / 4 : ℚ) ^ s.delta := by
          rw [← mul_zpow]; norm_num
        dsimp only [x, y]
        calc (3 / 2 : ℚ) * (3 / 2 : ℚ) ^ s.delta * (((s.g : ℚ) + (s.f : ℚ)) / 2)
            = (3 / 4 : ℚ) * ((3 / 2 : ℚ) ^ s.delta * (s.g : ℚ)) +
              (3 / 4 : ℚ) * ((3 / 2 : ℚ) ^ s.delta * (s.f : ℚ)) := by ring
          _ = (3 / 4 : ℚ) * ((3 / 2 : ℚ) ^ s.delta * (s.g : ℚ)) +
              (3 / 4 : ℚ) * (2 : ℚ) ^ s.delta * ((3 / 4 : ℚ) ^ s.delta * (s.f : ℚ)) := by
              rw [hBA]; ring
      change polyNorm (clampDelta (1 + s.delta)) _ _ ≤ _
      rw [show 1 + s.delta = s.delta + 1 by ring] at hX hY ⊢
      rw [hX, hY]
      exact polyNorm_T2 hdn x y
  · have hev : Even s.g := Int.not_odd_iff_even.mp hg
    have h2 := Int.even_iff.mp hev
    rw [divstep_of_even hev]
    have hdiv : ((s.g / 2 : ℤ) : ℚ) = (s.g : ℚ) / 2 := by
      have hmul : (2 : ℤ) * (s.g / 2) = s.g := by omega
      have hq : (2 : ℚ) * ((s.g / 2 : ℤ) : ℚ) = (s.g : ℚ) := by exact_mod_cast hmul
      linarith
    have hX : (3 / 4 : ℚ) ^ (1 + s.delta) * (s.f : ℚ) = (3 / 4 : ℚ) * x := by
      rw [add_comm, zpow_add_one_rat hA]; dsimp only [x]; ring
    have hY : (3 / 2 : ℚ) ^ (1 + s.delta) * ((s.g / 2 : ℤ) : ℚ) = (3 / 4 : ℚ) * y := by
      rw [hdiv, add_comm, zpow_add_one_rat hB]; dsimp only [y]; ring
    change polyNorm (clampDelta (1 + s.delta)) _ _ ≤ _
    rw [show 1 + s.delta = s.delta + 1 by ring] at hX hY ⊢
    rw [hX, hY]
    exact polyNorm_T3 s.delta x y

/-- Iterated Lyapunov contraction: `lyapunov (divstepN n s) ≤ (11 / 14)^n * lyapunov s`. -/
theorem lyapunov_divstepN_le (n : ℕ) {s : DivstepState} (hf : Odd s.f) :
    lyapunov (divstepN n s) ≤ (11 / 14 : ℚ) ^ n * lyapunov s := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [divstepN_succ]
    calc lyapunov (divstep (divstepN k s))
        ≤ (11 / 14 : ℚ) * lyapunov (divstepN k s) := lyapunov_divstep_le (divstepN_odd_f k hf)
      _ ≤ (11 / 14 : ℚ) * ((11 / 14 : ℚ) ^ k * lyapunov s) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (11 / 14 : ℚ) ^ (k + 1) * lyapunov s := by ring

/-- Nonzero integer endpoint lower bound: whenever `s.f ≠ 0` and `s.g ≠ 0`, `1000 ≤ lyapunov s`. -/
theorem thousand_le_lyapunov_of_ne_zero {s : DivstepState} (hf : s.f ≠ 0) (hg : s.g ≠ 0) :
    (1000 : ℚ) ≤ lyapunov s := by
  have hf1 : (1 : ℚ) ≤ |(s.f : ℚ)| := by
    have : (1 : ℤ) ≤ |s.f| := Int.one_le_abs hf
    exact_mod_cast this
  have hg1 : (1 : ℚ) ≤ |(s.g : ℚ)| := by
    have : (1 : ℤ) ≤ |s.g| := Int.one_le_abs hg
    exact_mod_cast this
  have hS := checkAllSeeds_eq_true
  simp only [checkAllSeeds, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4a⟩, hs4b⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩ := hS
  set x : ℚ := (3 / 4 : ℚ) ^ s.delta * (s.f : ℚ)
  set y : ℚ := (3 / 2 : ℚ) ^ s.delta * (s.g : ℚ)
  have hx_abs : (3 / 4 : ℚ) ^ s.delta ≤ |x| := by
    have hp : 0 ≤ (3 / 4 : ℚ) ^ s.delta := zpow_nonneg (by norm_num) _
    rw [abs_mul, abs_of_nonneg hp]
    nlinarith
  have hy_abs : (3 / 2 : ℚ) ^ s.delta ≤ |y| := by
    have hp : 0 ≤ (3 / 2 : ℚ) ^ s.delta := zpow_nonneg (by norm_num) _
    rw [abs_mul, abs_of_nonneg hp]
    nlinarith
  change (1000 : ℚ) ≤ polyNorm (clampDelta s.delta) x y
  by_cases hd0 : s.delta ≤ -4
  · have hc : clampDelta s.delta = 0 := by simp [clampDelta, hd0]
    rw [hc]
    have hpow : (3 / 4 : ℚ) ^ (-4 : ℤ) ≤ (3 / 4 : ℚ) ^ s.delta := by
      have h1 : (4 / 3 : ℚ) ^ (4 : ℤ) ≤ (4 / 3 : ℚ) ^ (-s.delta) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 4 / 3) (by omega)
      have h2 : (3 / 4 : ℚ) ^ (-4 : ℤ) = (4 / 3 : ℚ) ^ (4 : ℤ) := by norm_num
      have h3 : (3 / 4 : ℚ) ^ s.delta = (4 / 3 : ℚ) ^ (-s.delta) := by
        rw [zpow_neg, ← inv_zpow]; norm_num
      linarith
    have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 256) hs0 x y
    have hval : (81000 / 256 : ℚ) * (3 / 4 : ℚ) ^ (-4 : ℤ) = 1000 := by norm_num
    have hmul : |(81000 / 256 : ℚ) * x| = (81000 / 256 : ℚ) * |x| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    simp only [Int.cast_zero, zero_div, zero_mul, add_zero, Nat.cast_one, div_one, one_mul] at hcert
    change _ ≤ listNorm (facets 0) x y
    nlinarith
  · by_cases hd3 : s.delta = -3
    · have hc : clampDelta s.delta = 1 := by simp [clampDelta, hd3]
      rw [hc]
      have hpow : (3 / 4 : ℚ) ^ s.delta = 64 / 27 := by rw [hd3]; norm_num
      have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 64) hs1 x y
      have hmul : |(27000 / 64 : ℚ) * x| = (27000 / 64 : ℚ) * |x| := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
      simp only [Int.cast_zero, zero_div, zero_mul, add_zero, Nat.cast_one, div_one,
        one_mul] at hcert
      change _ ≤ listNorm (facets 1) x y
      nlinarith
    · by_cases hd2 : s.delta = -2
      · have hc : clampDelta s.delta = 2 := by simp [clampDelta, hd2]
        rw [hc]
        have hpow : (3 / 4 : ℚ) ^ s.delta = 16 / 9 := by rw [hd2]; norm_num
        have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 16) hs2 x y
        have hmul : |(9000 / 16 : ℚ) * x| = (9000 / 16 : ℚ) * |x| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        simp only [Int.cast_zero, zero_div, zero_mul, add_zero, Nat.cast_one, div_one,
          one_mul] at hcert
        change _ ≤ listNorm (facets 2) x y
        nlinarith
      · by_cases hd1 : s.delta = -1
        · have hc : clampDelta s.delta = 3 := by simp [clampDelta, hd1]
          rw [hc]
          have hpow : (3 / 4 : ℚ) ^ s.delta = 4 / 3 := by rw [hd1]; norm_num
          have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 4) hs3 x y
          have hmul : |(3000 / 4 : ℚ) * x| = (3000 / 4 : ℚ) * |x| := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
          simp only [Int.cast_zero, zero_div, zero_mul, add_zero, Nat.cast_one, div_one,
            one_mul] at hcert
          change _ ≤ listNorm (facets 3) x y
          nlinarith
        · by_cases hdz : s.delta = 0
          · have hc : clampDelta s.delta = 4 := by simp [clampDelta, hdz]
            rw [hc]
            have hx1 : 1 ≤ |x| := by rw [hdz, zpow_zero] at hx_abs; exact hx_abs
            have hy1 : 1 ≤ |y| := by rw [hdz, zpow_zero] at hy_abs; exact hy_abs
            have hca := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 1) hs4a x y
            have hcb := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 1) hs4b x y
            simp only [Nat.cast_one, div_one, one_mul, Int.cast_ofNat, Int.cast_neg] at hca hcb
            change _ ≤ listNorm (facets 4) x y
            cases abs_cases x <;> cases abs_cases y <;>
              cases abs_cases ((500 : ℚ) * x + (500 : ℚ) * y) <;>
              cases abs_cases ((500 : ℚ) * x + (-500 : ℚ) * y)
            all_goals linarith
          · by_cases hdp1 : s.delta = 1
            · have hc : clampDelta s.delta = 5 := by simp [clampDelta, hdp1]
              rw [hc]
              have hpow : (3 / 2 : ℚ) ^ s.delta = 3 / 2 := by rw [hdp1]; norm_num
              have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 3)
                hs5 x y
              have hmul : |(2000 / 3 : ℚ) * y| = (2000 / 3 : ℚ) * |y| := by
                rw [abs_mul, abs_of_nonneg (by norm_num)]
              simp only [Int.cast_zero, zero_div, zero_mul, zero_add, Nat.cast_one, div_one,
                one_mul] at hcert
              change _ ≤ listNorm (facets 5) x y
              nlinarith
            · by_cases hdp2 : s.delta = 2
              · have hc : clampDelta s.delta = 6 := by simp [clampDelta, hdp2]
                rw [hc]
                have hpow : (3 / 2 : ℚ) ^ s.delta = 9 / 4 := by rw [hdp2]; norm_num
                have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 9)
                  hs6 x y
                have hmul : |(4000 / 9 : ℚ) * y| = (4000 / 9 : ℚ) * |y| := by
                  rw [abs_mul, abs_of_nonneg (by norm_num)]
                simp only [Int.cast_zero, zero_div, zero_mul, zero_add, Nat.cast_one, div_one,
                  one_mul] at hcert
                change _ ≤ listNorm (facets 6) x y
                nlinarith
              · by_cases hdp3 : s.delta = 3
                · have hc : clampDelta s.delta = 7 := by simp [clampDelta, hdp3]
                  rw [hc]
                  have hpow : (3 / 2 : ℚ) ^ s.delta = 27 / 8 := by rw [hdp3]; norm_num
                  have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 27)
                    hs7 x y
                  have hmul : |(8000 / 27 : ℚ) * y| = (8000 / 27 : ℚ) * |y| := by
                    rw [abs_mul, abs_of_nonneg (by norm_num)]
                  simp only [Int.cast_zero, zero_div, zero_mul, zero_add, Nat.cast_one, div_one,
                    one_mul] at hcert
                  change _ ≤ listNorm (facets 7) x y
                  nlinarith
                · have hge4 : 4 ≤ s.delta := by omega
                  have hc : clampDelta s.delta = 8 := by unfold clampDelta; split_ifs; omega
                  rw [hc]
                  have hpow : (3 / 2 : ℚ) ^ (4 : ℤ) ≤ (3 / 2 : ℚ) ^ s.delta :=
                    zpow_le_zpow_right₀ (by norm_num) hge4
                  have hcert := abs_le_of_checkPairInt (by norm_num : 0 < 1) (by norm_num : 0 < 81)
                    hs8 x y
                  have hval : (16000 / 81 : ℚ) * (3 / 2 : ℚ) ^ (4 : ℤ) = 1000 := by norm_num
                  have hmul : |(16000 / 81 : ℚ) * y| = (16000 / 81 : ℚ) * |y| := by
                    rw [abs_mul, abs_of_nonneg (by norm_num)]
                  simp only [Int.cast_zero, zero_div, zero_mul, zero_add, Nat.cast_one, div_one,
                    one_mul] at hcert
                  change _ ≤ listNorm (facets 8) x y
                  nlinarith

/-! ### Unconditional Termination and 256-Bit Bound (`≤ 744 = 12 * 62`) -/

/-- General termination of safegcd (Section 3): for every `s : DivstepState` with odd `s.f`,
there exists `n : ℕ` such that `(divstepN n s).g = 0`. -/
theorem divstep_terminates {s : DivstepState} (hf : Odd s.f) :
    ∃ n : ℕ, (divstepN n s).g = 0 := by
  -- Use `(11 / 14)^3 < 1 / 2` and `q < q.num.natAbs + 1` for explicit `n = 3 * k`.
  set q : ℚ := lyapunov s / 1000
  set k : ℕ := q.num.natAbs + 1
  have hk : q < (k : ℚ) := by
    have hq_le : q ≤ (q.num.natAbs : ℚ) := by
      have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := Nat.one_le_cast.mpr q.pos
      have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
        rw [← Int.cast_natCast]
        exact Int.cast_le.mpr Int.le_natAbs
      have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      have hnn : (0 : ℚ) ≤ (q.num.natAbs : ℚ) := Nat.cast_nonneg _
      nlinarith
    have hlt : (q.num.natAbs : ℚ) < (k : ℚ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  have hstep3 : (11 / 14 : ℚ) ^ 3 ≤ 1 / 2 := by norm_num
  have hpow : (11 / 14 : ℚ) ^ (3 * k) ≤ (1 / 2 : ℚ) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hstep3 k
  have h2k : (k : ℚ) < (2 : ℚ) ^ k := by
    have hnat : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hsmall : (11 / 14 : ℚ) ^ (3 * k) * lyapunov s < 1000 := by
    have hV : 0 ≤ lyapunov s := lyapunov_nonneg s
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    calc (11 / 14 : ℚ) ^ (3 * k) * lyapunov s
        ≤ (1 / 2 : ℚ) ^ k * lyapunov s := mul_le_mul_of_nonneg_right hpow hV
      _ = lyapunov s / (2 : ℚ) ^ k := by rw [one_div, inv_pow, div_eq_inv_mul]
      _ < 1000 := by
          rw [div_lt_iff₀ h2pos]
          have hlt : lyapunov s < 1000 * (k : ℚ) := by
            dsimp only [q] at hk; linarith
          nlinarith
  refine ⟨3 * k, ?_⟩
  by_contra hgne
  have hfne : (divstepN (3 * k) s).f ≠ 0 := by
    intro h0
    have hodd := divstepN_odd_f (3 * k) hf
    rw [h0] at hodd
    rcases hodd with ⟨m, hm⟩
    omega
  have hlo := thousand_le_lyapunov_of_ne_zero hfne hgne
  have hhi := lyapunov_divstepN_le (3 * k) hf
  linarith

/-- Explicit initial Lyapunov bound at `delta = 1` for inputs with `|f| ≤ M` and `|g| ≤ M`. -/
theorem lyapunov_init_le {f g : ℤ} {M : ℚ} (hM : 0 ≤ M)
    (hf : |(f : ℚ)| ≤ M) (hg : |(g : ℚ)| ≤ M) :
    lyapunov ⟨1, f, g⟩ ≤ 2000 * M := by
  change listNorm (facets 5) ((3 / 4 : ℚ) ^ (1 : ℤ) * (f : ℚ))
    ((3 / 2 : ℚ) ^ (1 : ℤ) * (g : ℚ)) ≤ 2000 * M
  rw [zpow_one, zpow_one, listNorm_le_iff]
  refine ⟨by linarith, fun p hp => ?_⟩
  have h1 : |(p.1 : ℚ) * ((3 / 4 : ℚ) * (f : ℚ)) + (p.2 : ℚ) * ((3 / 2 : ℚ) * (g : ℚ))| ≤
      (|(p.1 : ℚ)| * (3 / 4 : ℚ) + |(p.2 : ℚ)| * (3 / 2 : ℚ)) * M := by
    calc |(p.1 : ℚ) * ((3 / 4 : ℚ) * (f : ℚ)) + (p.2 : ℚ) * ((3 / 2 : ℚ) * (g : ℚ))|
        ≤ |(p.1 : ℚ) * ((3 / 4 : ℚ) * (f : ℚ))| + |(p.2 : ℚ) * ((3 / 2 : ℚ) * (g : ℚ))| :=
          abs_add_le _ _
      _ = |(p.1 : ℚ)| * (3 / 4 : ℚ) * |(f : ℚ)| + |(p.2 : ℚ)| * (3 / 2 : ℚ) * |(g : ℚ)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3 / 4),
            abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3 / 2)]
          ring
      _ ≤ |(p.1 : ℚ)| * (3 / 4 : ℚ) * M + |(p.2 : ℚ)| * (3 / 2 : ℚ) * M := by
          gcongr
      _ = (|(p.1 : ℚ)| * (3 / 4 : ℚ) + |(p.2 : ℚ)| * (3 / 2 : ℚ)) * M := by ring
  have h2 : |(p.1 : ℚ)| * (3 / 4 : ℚ) + |(p.2 : ℚ)| * (3 / 2 : ℚ) ≤ 2000 := by
    simp only [facets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  nlinarith

/-- Explicit 256-bit iteration bound (Section 8, Figure 14 line 666): for all 256-bit inputs
`Odd f`, `|f| < 2^256`, `|g| < 2^256` starting at `delta = 1`, `divstep` reaches `g = 0` within
`744 = 12 * 62` iterations. -/
theorem divstep_terminates_744 {f g : ℤ} (hf : Odd f)
    (hfb : |f| < 2 ^ 256) (hgb : |g| < 2 ^ 256) :
    (divstepN 744 ⟨1, f, g⟩).g = 0 := by
  by_contra hgne
  have hfne : (divstepN 744 ⟨1, f, g⟩).f ≠ 0 := by
    intro h0
    have hodd := divstepN_odd_f 744 (s := ⟨1, f, g⟩) hf
    rw [h0] at hodd
    rcases hodd with ⟨m, hm⟩
    omega
  have hlo : (1000 : ℚ) ≤ lyapunov (divstepN 744 ⟨1, f, g⟩) :=
    thousand_le_lyapunov_of_ne_zero hfne hgne
  have hinit : lyapunov ⟨1, f, g⟩ ≤ 2000 * (2 : ℚ) ^ 256 := by
    apply lyapunov_init_le (by positivity)
    · have : |(f : ℚ)| ≤ (2 : ℚ) ^ 256 := by exact_mod_cast hfb.le
      exact this
    · have : |(g : ℚ)| ≤ (2 : ℚ) ^ 256 := by exact_mod_cast hgb.le
      exact this
  have h124 : (11 / 14 : ℚ) ^ 124 < 1 / (2 : ℚ) ^ 43 := by norm_num
  have h744 : (11 / 14 : ℚ) ^ 744 < 1 / (2 : ℚ) ^ 258 := by
    have h6 : ((11 / 14 : ℚ) ^ 124) ^ 6 < (1 / (2 : ℚ) ^ 43) ^ 6 :=
      pow_lt_pow_left₀ h124 (by positivity) (by norm_num)
    have hl : (11 / 14 : ℚ) ^ 744 = ((11 / 14 : ℚ) ^ 124) ^ 6 := by
      rw [← pow_mul]
    have hr : (1 / (2 : ℚ) ^ 43) ^ 6 = 1 / (2 : ℚ) ^ 258 := by
      rw [one_div_pow, ← pow_mul]
    rw [hl, ← hr]
    exact h6
  have hhi := lyapunov_divstepN_le 744 (s := ⟨1, f, g⟩) hf
  have hprod : (11 / 14 : ℚ) ^ 744 * (2000 * (2 : ℚ) ^ 256) < 1000 := by
    have hpos : (0 : ℚ) < 2000 * (2 : ℚ) ^ 256 := by positivity
    have h258 : (1 / (2 : ℚ) ^ 258) * (2000 * (2 : ℚ) ^ 256) = 500 := by
      have h2eq : (2 : ℚ) ^ 258 = (2 : ℚ) ^ 256 * 4 := by
        rw [show (258 : ℕ) = 256 + 2 by rfl, pow_add]; norm_num
      have hne : (2 : ℚ) ^ 256 ≠ 0 := by positivity
      rw [h2eq]
      field_simp [hne]
      norm_num
    calc (11 / 14 : ℚ) ^ 744 * (2000 * (2 : ℚ) ^ 256)
        < (1 / (2 : ℚ) ^ 258) * (2000 * (2 : ℚ) ^ 256) :=
          mul_lt_mul_of_pos_right h744 hpos
      _ = 500 := h258
      _ < 1000 := by norm_num
  have hpow_nn : (0 : ℚ) ≤ (11 / 14 : ℚ) ^ 744 := by positivity
  have hchain : lyapunov (divstepN 744 ⟨1, f, g⟩) < 1000 :=
    calc lyapunov (divstepN 744 ⟨1, f, g⟩)
        ≤ (11 / 14 : ℚ) ^ 744 * lyapunov ⟨1, f, g⟩ := hhi
      _ ≤ (11 / 14 : ℚ) ^ 744 * (2000 * (2 : ℚ) ^ 256) := mul_le_mul_of_nonneg_left hinit hpow_nn
      _ < 1000 := hprod
  exact not_lt_of_ge hlo hchain

end Papers.arxiv_2507_17956
