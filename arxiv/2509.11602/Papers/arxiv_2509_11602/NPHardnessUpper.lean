module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.NPHardnessPoljak

/-!
# Truncation-Free Upper Bound on Poljak 2-Subdivision Gadgets for Theorem 1

Given a nonempty edge list `E` and any vertex cover `S` of `E`, this module explicitly constructs a
factorization `F` and truncation-free (`numTypeC = 0`, depth `≤ 1`) `ValidReferenceStructure` on
`gadgetString (poljakGadgets E)` with `F.length + 2 * E.length ≤ 12 * E.length + S.card`, matching
the remark at `main.tex:134-135` that optimal solutions on the reduced instance use no truncation
rules.

## Main results

* `Papers.arxiv_2509_11602.poljak_upper_of_vertexCover`: truncation-free upper bound from any
  vertex cover.
-/

public section

namespace Papers.arxiv_2509_11602

section UpperConstruction

private theorem foldl_max_spec_np (L : List ℕ) (init : ℕ) :
    init ≤ L.foldl max init ∧
    (L.foldl max init = init ∨ L.foldl max init ∈ L) ∧
    ∀ x ∈ L, x ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max init a)
    refine ⟨le_trans (le_max_left _ _) h1, ?_, fun x hx => ?_⟩
    · rcases h2 with heq | hmem
      · rcases le_total init a with hle | hle
        · right; left; rw [heq, max_eq_right hle]
        · left; rw [heq, max_eq_left hle]
      · right; right; exact hmem
    · rcases hx with rfl | htl
      · exact le_trans (le_max_right _ _) h1
      · exact h3 x htl

/-- Block factorization mode (`0` = 4 length-1 anchor factors, `1` = left digram `[x, y], [z], [s]`,
`2` = right digram `[x], [y, z], [s]`). -/
private def poljakBlockMode (E : List (ℕ × ℕ)) (S₀ : Finset ℕ) (firstOcc : ℕ → ℕ)
    (r : ℕ) : ℕ :=
  if hj : r / 3 < E.length then
    let u := (E[r / 3]'hj).1
    let v := (E[r / 3]'hj).2
    if r % 3 = 0 then if u ∈ S₀ ∧ firstOcc u < r then 1 else 0
    else if r % 3 = 1 then if u ∉ S₀ then 1 else 0
    else if v ∈ S₀ then (if firstOcc v < r then 2 else 0) else 1
  else 0

/-- Unique referenced digram offset (`0` or `1`) inside an anchor block `r₀`. -/
private def poljakAnchorOff (E : List (ℕ × ℕ)) (S₀ : Finset ℕ) (r₀ : ℕ) : ℕ :=
  if hj : r₀ / 3 < E.length then
    if r₀ % 3 = 0 ∧ (E[r₀ / 3]'hj).1 ∈ S₀ then 0 else 1
  else 0

/-- Factors emitted for block `r` under `mode : ℕ → ℕ`. -/
private def poljakBlockFactors (E : List (ℕ × ℕ)) (mode : ℕ → ℕ) (r : ℕ) : List (List ℕ) :=
  let gs := poljakGadgets E
  if hr : r < gs.length then
    let g := gs[r]'hr
    let sep := 4 * r + 3
    if mode r = 1 then [[g.1, g.2.1], [g.2.2], [sep]]
    else if mode r = 2 then [[g.1], [g.2.1, g.2.2], [sep]]
    else [[g.1], [g.2.1], [g.2.2], [sep]]
  else []

/-- Full factorization of `gadgetString (poljakGadgets E)` induced by `mode`. -/
private def poljakFac (E : List (ℕ × ℕ)) (mode : ℕ → ℕ) : List (List ℕ) :=
  (List.range (3 * E.length)).flatMap (poljakBlockFactors E mode)

/-- Starting factor index of block `r` inside `poljakFac E mode`. -/
private def poljakBlockStart (E : List (ℕ × ℕ)) (mode : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((List.range r).flatMap (poljakBlockFactors E mode)).length

private theorem poljakBlockMode_le2 (E : List (ℕ × ℕ)) (S₀ : Finset ℕ) (firstOcc : ℕ → ℕ)
    (r : ℕ) :
    poljakBlockMode E S₀ firstOcc r = 0 ∨
    poljakBlockMode E S₀ firstOcc r = 1 ∨
    poljakBlockMode E S₀ firstOcc r = 2 := by
  unfold poljakBlockMode; dsimp only; split_ifs <;> omega

private theorem poljakAnchorOff_le1 (E : List (ℕ × ℕ)) (S₀ : Finset ℕ) (r₀ : ℕ) :
    poljakAnchorOff E S₀ r₀ = 0 ∨ poljakAnchorOff E S₀ r₀ = 1 := by
  unfold poljakAnchorOff; split_ifs <;> omega

private theorem poljakBlockFactors_mode0 {E : List (ℕ × ℕ)} {mode : ℕ → ℕ} {r : ℕ}
    (hr : r < 3 * E.length) (hm : mode r = 0) :
    poljakBlockFactors E mode r =
      [[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1],
       [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1],
       [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
       [4 * r + 3]] := by
  have hgs : r < (poljakGadgets E).length := by rw [length_poljakGadgets]; omega
  simp only [poljakBlockFactors, hgs, ↓reduceDIte, hm]; rfl

private theorem poljakBlockFactors_mode1 {E : List (ℕ × ℕ)} {mode : ℕ → ℕ} {r : ℕ}
    (hr : r < 3 * E.length) (hm : mode r = 1) :
    poljakBlockFactors E mode r =
      [[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1,
        ((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1],
       [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
       [4 * r + 3]] := by
  have hgs : r < (poljakGadgets E).length := by rw [length_poljakGadgets]; omega
  simp only [poljakBlockFactors, hgs, ↓reduceDIte, hm]; rfl

private theorem poljakBlockFactors_mode2 {E : List (ℕ × ℕ)} {mode : ℕ → ℕ} {r : ℕ}
    (hr : r < 3 * E.length) (hm : mode r = 2) :
    poljakBlockFactors E mode r =
      [[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1],
       [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1,
        ((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
       [4 * r + 3]] := by
  have hgs : r < (poljakGadgets E).length := by rw [length_poljakGadgets]; omega
  simp only [poljakBlockFactors, hgs, ↓reduceDIte, hm]; rfl

private theorem poljakBlockFactors_len {E : List (ℕ × ℕ)} {mode : ℕ → ℕ}
    (hmode : ∀ r, mode r = 0 ∨ mode r = 1 ∨ mode r = 2) {r : ℕ} (hr : r < 3 * E.length) :
    (poljakBlockFactors E mode r).length = if mode r = 0 then 4 else 3 := by
  rcases hmode r with h | h | h
  · rw [poljakBlockFactors_mode0 hr h, h]; rfl
  · rw [poljakBlockFactors_mode1 hr h, h]; rfl
  · rw [poljakBlockFactors_mode2 hr h, h]; rfl

private theorem poljakBlockStart_succ (E : List (ℕ × ℕ)) (mode : ℕ → ℕ) (r : ℕ) :
    poljakBlockStart E mode (r + 1) =
      poljakBlockStart E mode r + (poljakBlockFactors E mode r).length := by
  simp only [poljakBlockStart, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.length_append]

private theorem poljakBlockStart_mono (E : List (ℕ × ℕ)) (mode : ℕ → ℕ) {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) : poljakBlockStart E mode r₁ ≤ poljakBlockStart E mode r₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih => rw [poljakBlockStart_succ]; omega

private theorem poljakFac_get_block {E : List (ℕ × ℕ)} {mode : ℕ → ℕ}
    {r : ℕ} (hr : r < 3 * E.length) {t : ℕ} (ht : t < (poljakBlockFactors E mode r).length) :
    (poljakFac E mode)[poljakBlockStart E mode r + t]'(by
      have h1 := poljakBlockStart_succ E mode r
      have h2 := poljakBlockStart_mono E mode (show r + 1 ≤ 3 * E.length by omega)
      change poljakBlockStart E mode r + t < poljakBlockStart E mode (3 * E.length)
      omega) = (poljakBlockFactors E mode r)[t]'ht := by
  have hsplit : List.range (3 * E.length) =
      List.range r ++ [r] ++ (List.range (3 * E.length - (r + 1))).map (r + 1 + ·) := by
    have h1 : List.range (r + 1) = List.range r ++ [r] := List.range_succ
    rw [← h1, ← List.range_add, Nat.add_sub_cancel' (by omega)]
  have hF_eq : poljakFac E mode =
      (List.range r).flatMap (poljakBlockFactors E mode) ++ poljakBlockFactors E mode r ++
        ((List.range (3 * E.length - (r + 1))).map (r + 1 + ·)).flatMap
          (poljakBlockFactors E mode) := by
    unfold poljakFac
    rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have h1 : (poljakFac E mode)[poljakBlockStart E mode r + t]'(by
      have := poljakBlockStart_succ E mode r
      have := poljakBlockStart_mono E mode (show r + 1 ≤ 3 * E.length by omega)
      change poljakBlockStart E mode r + t < poljakBlockStart E mode (3 * E.length); omega) =
      ((List.range r).flatMap (poljakBlockFactors E mode) ++
        poljakBlockFactors E mode r)[poljakBlockStart E mode r + t]'(by
        rw [List.length_append]; exact Nat.add_lt_add_left ht _) := by
    conv_lhs => simp only [hF_eq]
    rw [List.getElem_append_left]
  have hle_app :
      ((List.range r).flatMap (poljakBlockFactors E mode)).length ≤
        poljakBlockStart E mode r + t := by simp [poljakBlockStart]
  rw [h1, List.getElem_append_right hle_app]
  simp [poljakBlockStart]

private theorem poljakFac_isFactorization {E : List (ℕ × ℕ)} (hE : E ≠ []) {mode : ℕ → ℕ}
    (hmode : ∀ r, mode r = 0 ∨ mode r = 1 ∨ mode r = 2) :
    IsFactorization (gadgetString (poljakGadgets E)) (poljakFac E mode) := by
  set m := E.length
  set gs := poljakGadgets E
  have hgs_len : gs.length = 3 * m := length_poljakGadgets E
  have hflat : ∀ r (hr : r < 3 * m),
      (poljakBlockFactors E mode r).flatten =
        [(gs[r]'(by omega)).1, (gs[r]'(by omega)).2.1, (gs[r]'(by omega)).2.2, 4 * r + 3] := by
    intro r hr
    rcases hmode r with h | h | h
    · rw [poljakBlockFactors_mode0 hr h]; rfl
    · rw [poljakBlockFactors_mode1 hr h]; rfl
    · rw [poljakBlockFactors_mode2 hr h]; rfl
  have hflat_take : ∀ r (hr : r ≤ 3 * m),
      ((List.range r).flatMap (poljakBlockFactors E mode)).flatten =
        ((gs.take r).zipIdx).flatMap fun p => [p.1.1, p.1.2.1, p.1.2.2, 4 * p.2 + 3] := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
        ih (by omega), hflat r (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega : r < gs.length), Option.toList_some,
        List.zipIdx_append, List.length_take_of_le (by omega : r ≤ gs.length),
        List.flatMap_append]
      simp [List.zipIdx_cons]
  rw [isFactorization_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hflat_take (3 * m) le_rfl
    rw [show gs.take (3 * m) = gs from List.take_of_length_le (by omega)] at h1
    exact h1
  · intro hem
    have h0 : 0 < 3 * m := by have := List.length_pos_of_ne_nil hE; omega
    have h1 : (poljakBlockFactors E mode 0).length ≤ (poljakFac E mode).length := by
      have hsub : List.range (3 * m) = 0 :: (List.range (3 * m - 1)).map (· + 1) := by
        cases h3 : 3 * m with
        | zero => omega
        | succ k => simp [List.range_succ_eq_map]
      unfold poljakFac; rw [hsub, List.flatMap_cons, List.length_append]; omega
    rw [hem, poljakBlockFactors_len hmode h0] at h1
    simp only [List.length_nil] at h1
    split_ifs at h1 <;> omega
  · intro w hw
    simp only [poljakFac, List.mem_flatMap, List.mem_range] at hw
    obtain ⟨r, hr, hwr⟩ := hw
    rcases hmode r with h | h | h
    · rw [poljakBlockFactors_mode0 hr h] at hwr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwr
      rcases hwr with rfl | rfl | rfl | rfl <;> simp
    · rw [poljakBlockFactors_mode1 hr h] at hwr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwr
      rcases hwr with rfl | rfl | rfl <;> simp
    · rw [poljakBlockFactors_mode2 hr h] at hwr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwr
      rcases hwr with rfl | rfl | rfl <;> simp

private theorem poljakFac_factorStarts_blockStart {E : List (ℕ × ℕ)} {mode : ℕ → ℕ}
    (hmode : ∀ r, mode r = 0 ∨ mode r = 1 ∨ mode r = 2) {r : ℕ} (hr : r ≤ 3 * E.length) :
    factorStarts (poljakFac E mode) (poljakBlockStart E mode r) = 4 * r := by
  induction r with
  | zero => simp [poljakBlockStart, factorStarts_zero]
  | succ r ih =>
    have hle_end : poljakBlockStart E mode (r + 1) ≤ (poljakFac E mode).length :=
      poljakBlockStart_mono E mode hr
    rw [poljakBlockStart_succ] at hle_end ⊢
    rcases hmode r with hm | hm | hm
    · have hbf := poljakBlockFactors_mode0 (by omega : r < 3 * E.length) hm
      have hlen4 : (poljakBlockFactors E mode r).length = 4 := by rw [hbf]; rfl
      rw [hlen4] at hle_end ⊢
      have s0 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r < _ by omega)
      have s1 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r + 1 < _ by omega)
      have s2 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r + 2 < _ by omega)
      have s3 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r + 3 < _ by omega)
      have g0 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 0 < (poljakBlockFactors E mode r).length by omega)
      have g1 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 1 < (poljakBlockFactors E mode r).length by omega)
      have g2 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 2 < (poljakBlockFactors E mode r).length by omega)
      have g3 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 3 < (poljakBlockFactors E mode r).length by omega)
      simp only [Nat.add_zero] at g0
      have l0 : ((poljakFac E mode)[poljakBlockStart E mode r]'(by omega)).length = 1 := by
        rw [g0]; simp [hbf]
      have l1 : ((poljakFac E mode)[poljakBlockStart E mode r + 1]'(by omega)).length = 1 := by
        rw [g1]; simp [hbf]
      have l2 : ((poljakFac E mode)[poljakBlockStart E mode r + 2]'(by omega)).length = 1 := by
        rw [g2]; simp [hbf]
      have l3 : ((poljakFac E mode)[poljakBlockStart E mode r + 3]'(by omega)).length = 1 := by
        rw [g3]; simp [hbf]
      rw [l0] at s0; rw [l1] at s1; rw [l2] at s2; rw [l3] at s3
      rw [show poljakBlockStart E mode r + 4 = (poljakBlockStart E mode r + 3) + 1 by rfl, s3,
        show poljakBlockStart E mode r + 3 = (poljakBlockStart E mode r + 2) + 1 by rfl, s2,
        show poljakBlockStart E mode r + 2 = (poljakBlockStart E mode r + 1) + 1 by rfl, s1,
        s0, ih (by omega)]
      omega
    · have hbf := poljakBlockFactors_mode1 (by omega : r < 3 * E.length) hm
      have hlen3 : (poljakBlockFactors E mode r).length = 3 := by rw [hbf]; rfl
      rw [hlen3] at hle_end ⊢
      have s0 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r < _ by omega)
      have s1 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r + 1 < _ by omega)
      have s2 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r + 2 < _ by omega)
      have g0 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 0 < (poljakBlockFactors E mode r).length by omega)
      have g1 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 1 < (poljakBlockFactors E mode r).length by omega)
      have g2 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 2 < (poljakBlockFactors E mode r).length by omega)
      simp only [Nat.add_zero] at g0
      have l0 : ((poljakFac E mode)[poljakBlockStart E mode r]'(by omega)).length = 2 := by
        rw [g0]; simp [hbf]
      have l1 : ((poljakFac E mode)[poljakBlockStart E mode r + 1]'(by omega)).length = 1 := by
        rw [g1]; simp [hbf]
      have l2 : ((poljakFac E mode)[poljakBlockStart E mode r + 2]'(by omega)).length = 1 := by
        rw [g2]; simp [hbf]
      rw [l0] at s0; rw [l1] at s1; rw [l2] at s2
      rw [show poljakBlockStart E mode r + 3 = (poljakBlockStart E mode r + 2) + 1 by rfl, s2,
        show poljakBlockStart E mode r + 2 = (poljakBlockStart E mode r + 1) + 1 by rfl, s1,
        s0, ih (by omega)]
      omega
    · have hbf := poljakBlockFactors_mode2 (by omega : r < 3 * E.length) hm
      have hlen3 : (poljakBlockFactors E mode r).length = 3 := by rw [hbf]; rfl
      rw [hlen3] at hle_end ⊢
      have s0 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r < _ by omega)
      have s1 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r + 1 < _ by omega)
      have s2 := factorStarts_succ (F := poljakFac E mode)
        (show poljakBlockStart E mode r + 2 < _ by omega)
      have g0 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 0 < (poljakBlockFactors E mode r).length by omega)
      have g1 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 1 < (poljakBlockFactors E mode r).length by omega)
      have g2 := poljakFac_get_block (E := E) (mode := mode) (by omega : r < 3 * E.length)
        (show 2 < (poljakBlockFactors E mode r).length by omega)
      simp only [Nat.add_zero] at g0
      have l0 : ((poljakFac E mode)[poljakBlockStart E mode r]'(by omega)).length = 1 := by
        rw [g0]; simp [hbf]
      have l1 : ((poljakFac E mode)[poljakBlockStart E mode r + 1]'(by omega)).length = 2 := by
        rw [g1]; simp [hbf]
      have l2 : ((poljakFac E mode)[poljakBlockStart E mode r + 2]'(by omega)).length = 1 := by
        rw [g2]; simp [hbf]
      rw [l0] at s0; rw [l1] at s1; rw [l2] at s2
      rw [show poljakBlockStart E mode r + 3 = (poljakBlockStart E mode r + 2) + 1 by rfl, s2,
        show poljakBlockStart E mode r + 2 = (poljakBlockStart E mode r + 1) + 1 by rfl, s1,
        s0, ih (by omega)]
      omega

private theorem poljakFac_find_block {E : List (ℕ × ℕ)} (hE : E ≠ []) {mode : ℕ → ℕ}
    (k : Fin (poljakFac E mode).length) :
    ∃ r : ℕ, ∃ _ : r < 3 * E.length,
      poljakBlockStart E mode r ≤ k.1 ∧ k.1 < poljakBlockStart E mode (r + 1) := by
  let L := (List.range (3 * E.length)).filter fun r => decide (poljakBlockStart E mode r ≤ k.1)
  have hL : ∀ r, r ∈ L ↔ r < 3 * E.length ∧ poljakBlockStart E mode r ≤ k.1 := by intro r; simp [L]
  obtain ⟨_, hmem, hmax⟩ := foldl_max_spec_np L 0
  set r := L.foldl max 0
  have hr_lt : r < 3 * E.length ∧ poljakBlockStart E mode r ≤ k.1 := by
    rcases hmem with h0 | hm
    · rw [h0]; have := List.length_pos_of_ne_nil hE
      exact ⟨by omega, by simp [poljakBlockStart]⟩
    · exact (hL r).mp hm
  refine ⟨r, hr_lt.1, hr_lt.2, ?_⟩
  by_contra hge; push Not at hge
  by_cases hlt : r + 1 < 3 * E.length
  · have := hmax (r + 1) ((hL (r + 1)).mpr ⟨hlt, hge⟩); omega
  · have heq : r + 1 = 3 * E.length := by omega
    rw [heq] at hge
    change (poljakFac E mode).length ≤ k.1 at hge; omega

private theorem poljakFac_anchor_slice {E : List (ℕ × ℕ)} (hE : E ≠ []) {mode : ℕ → ℕ}
    (hmode : ∀ r, mode r = 0 ∨ mode r = 1 ∨ mode r = 2)
    {r₀ : ℕ} (hr₀ : r₀ < 3 * E.length) (hm0 : mode r₀ = 0) :
    (poljakBlockFactors E mode r₀).length = 4 ∧
    factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀) = 4 * r₀ ∧
    factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀ + 1) = 4 * r₀ + 1 ∧
    factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀ + 2) = 4 * r₀ + 2 ∧
    factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀ + 3) = 4 * r₀ + 3 ∧
    slice (gadgetString (poljakGadgets E))
      (factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀))
      (factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀ + 2)) =
      [((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).1,
       ((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.1] ∧
    slice (gadgetString (poljakGadgets E))
      (factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀ + 1))
      (factorStarts (poljakFac E mode) (poljakBlockStart E mode r₀ + 3)) =
      [((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.1,
       ((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.2] := by
  set F := poljakFac E mode
  set T := gadgetString (poljakGadgets E)
  set bs := poljakBlockStart E mode r₀
  have hF_fac := poljakFac_isFactorization hE hmode
  have hbf := poljakBlockFactors_mode0 hr₀ hm0
  have hblen : (poljakBlockFactors E mode r₀).length = 4 := by rw [hbf]; rfl
  have hbs_le : bs + 4 ≤ F.length := by
    have h1 := poljakBlockStart_succ E mode r₀
    have h2 := poljakBlockStart_mono E mode (show r₀ + 1 ≤ 3 * E.length by omega)
    change bs + 4 ≤ poljakBlockStart E mode (3 * E.length); omega
  have hget0 : F[bs]'(by omega) =
      [((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).1] := by
    have h := poljakFac_get_block hr₀ (show 0 < (poljakBlockFactors E mode r₀).length by omega)
    simp only [Nat.add_zero] at h; rw [h]; simp [hbf]
  have hget1 : F[bs + 1]'(by omega) =
      [((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.1] := by
    rw [poljakFac_get_block hr₀ (show 1 < (poljakBlockFactors E mode r₀).length by omega)]
    simp [hbf]
  have hget2 : F[bs + 2]'(by omega) =
      [((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.2] := by
    rw [poljakFac_get_block hr₀ (show 2 < (poljakBlockFactors E mode r₀).length by omega)]
    simp [hbf]
  have hfs0 : factorStarts F bs = 4 * r₀ := poljakFac_factorStarts_blockStart hmode (by omega)
  have hfs1 : factorStarts F (bs + 1) = 4 * r₀ + 1 := by
    rw [factorStarts_succ (show bs < F.length by omega), hfs0, hget0]; rfl
  have hfs2 : factorStarts F (bs + 2) = 4 * r₀ + 2 := by
    rw [factorStarts_succ (show bs + 1 < F.length by omega), hfs1, hget1]; rfl
  have hfs3 : factorStarts F (bs + 3) = 4 * r₀ + 3 := by
    rw [factorStarts_succ (show bs + 2 < F.length by omega), hfs2, hget2]; rfl
  have hsl02 : slice T (factorStarts F bs) (factorStarts F (bs + 2)) =
      [((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).1,
       ((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.1] := by
    rw [slice_factorStarts_eq hF_fac (by omega)]
    have hdt : (F.drop bs).take 2 = [F[bs]'(by omega), F[bs + 1]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro o _ ho2
        have ho : o = 0 ∨ o = 1 := by simp at ho2; omega
        rcases ho with rfl | rfl <;> simp
    rw [show bs + 2 - bs = 2 by omega, hdt, hget0, hget1]; rfl
  have hsl13 : slice T (factorStarts F (bs + 1)) (factorStarts F (bs + 3)) =
      [((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.1,
       ((poljakGadgets E)[r₀]'(by rw [length_poljakGadgets]; omega)).2.2] := by
    rw [slice_factorStarts_eq hF_fac (by omega)]
    have hdt : (F.drop (bs + 1)).take 2 = [F[bs + 1]'(by omega), F[bs + 2]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro o _ ho2
        have ho : o = 0 ∨ o = 1 := by simp at ho2; omega
        rcases ho with rfl | rfl <;> simp
    rw [show bs + 3 - (bs + 1) = 2 by omega, hdt, hget1, hget2]; rfl
  exact ⟨hblen, hfs0, hfs1, hfs2, hfs3, hsl02, hsl13⟩

private theorem poljakFac_card_eq {E : List (ℕ × ℕ)} {mode : ℕ → ℕ}
    (hmode : ∀ r, mode r = 0 ∨ mode r = 1 ∨ mode r = 2) :
    (poljakFac E mode).length +
      (Finset.univ.filter fun r : Fin (3 * E.length) => mode r.1 ≠ 0).card =
      12 * E.length := by
  classical
  have hsum : (poljakFac E mode).length =
      ∑ r ∈ Finset.range (3 * E.length), (poljakBlockFactors E mode r).length := by
    unfold poljakFac
    have hgen : ∀ l : List ℕ,
        (l.flatMap (poljakBlockFactors E mode)).length =
          (l.map (fun r => (poljakBlockFactors E mode r).length)).sum := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih]
    rw [hgen]; clear hgen
    induction (3 * E.length) with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  have hsum' : (poljakFac E mode).length =
      ∑ r : Fin (3 * E.length), (if mode r.1 = 0 then 4 else 3) := by
    rw [hsum, Fin.sum_univ_eq_sum_range (fun i => if mode i = 0 then 4 else 3)]
    exact Finset.sum_congr rfl fun r hr => poljakBlockFactors_len hmode (Finset.mem_range.mp hr)
  have hadd : ∑ r : Fin (3 * E.length), ((if mode r.1 = 0 then 4 else 3) +
      if mode r.1 ≠ 0 then 1 else 0) = 12 * E.length := by
    have : ∀ r : Fin (3 * E.length), (if mode r.1 = 0 then 4 else 3) +
        (if mode r.1 ≠ 0 then 1 else 0) = 4 := by
      intro r; by_cases h0 : mode r.1 = 0 <;> simp [h0]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  rw [Finset.sum_add_distrib, ← hsum'] at hadd
  have hsc : (∑ r : Fin (3 * E.length), if mode r.1 ≠ 0 then 1 else 0) =
      (Finset.univ.filter fun r : Fin (3 * E.length) => mode r.1 ≠ 0).card := by
    simp only [Finset.sum_boole, Nat.cast_id]
  rw [hsc] at hadd; exact hadd

private theorem poljak_upper_ref_of_gt1 {E : List (ℕ × ℕ)} (hE : E ≠ [])
    {S₀ : Finset ℕ} (hS0_cov : ∀ j : Fin E.length, (E[j.1]).1 ∈ S₀ ∨ (E[j.1]).2 ∈ S₀)
    {firstOcc : ℕ → ℕ}
    (hfirst_spec : ∀ u ∈ S₀, firstOcc u < 3 * E.length ∧
      ∃ hj : firstOcc u / 3 < E.length,
        (firstOcc u % 3 = 0 ∧ (E[firstOcc u / 3]'hj).1 = u) ∨
        (firstOcc u % 3 = 2 ∧ (E[firstOcc u / 3]'hj).2 = u))
    (k : Fin (poljakFac E (poljakBlockMode E S₀ firstOcc)).length)
    (hk : 1 < (poljakFac E (poljakBlockMode E S₀ firstOcc))[k.1].length) :
    ∃ r₀ : ℕ, r₀ < 3 * E.length ∧ poljakBlockMode E S₀ firstOcc r₀ = 0 ∧
      poljakBlockStart E (poljakBlockMode E S₀ firstOcc) r₀ + poljakAnchorOff E S₀ r₀ + 1 < k.1 ∧
      (poljakFac E (poljakBlockMode E S₀ firstOcc))[k.1] = slice (gadgetString (poljakGadgets E))
        (factorStarts (poljakFac E (poljakBlockMode E S₀ firstOcc))
          (poljakBlockStart E (poljakBlockMode E S₀ firstOcc) r₀ + poljakAnchorOff E S₀ r₀))
        (factorStarts (poljakFac E (poljakBlockMode E S₀ firstOcc))
          (poljakBlockStart E (poljakBlockMode E S₀ firstOcc) r₀ +
            poljakAnchorOff E S₀ r₀ + 2)) := by
  revert k hk
  set m := E.length
  set mode := poljakBlockMode E S₀ firstOcc
  set F := poljakFac E mode
  intro k hk
  have hmode : ∀ r, mode r = 0 ∨ mode r = 1 ∨ mode r = 2 := poljakBlockMode_le2 E S₀ firstOcc
  have hmode_first : ∀ u ∈ S₀, mode (firstOcc u) = 0 := by
    intro u hu
    obtain ⟨_, hj, ⟨hm0, hu1⟩ | ⟨hm2, hu2⟩⟩ := hfirst_spec u hu
    · unfold mode poljakBlockMode
      simp only [hj, ↓reduceDIte, hm0, ↓reduceIte, hu1, lt_irrefl, and_false]
    · unfold mode poljakBlockMode
      simp only [hj, ↓reduceDIte, hm2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        hu2, hu, lt_irrefl]
  obtain ⟨r, hr, hlo, hhi⟩ := poljakFac_find_block (mode := mode) hE k
  have hsub := poljakBlockStart_succ E mode r
  set t := k.1 - poljakBlockStart E mode r
  have ht_lt : t < (poljakBlockFactors E mode r).length := by omega
  have hFk : F[k.1] = (poljakBlockFactors E mode r)[t]'ht_lt := by
    have h := poljakFac_get_block hr ht_lt
    simpa only [F, show poljakBlockStart E mode r + t = k.1 by omega] using h
  have hmode_ne0 : mode r ≠ 0 := by
    intro h0
    have hbf := poljakBlockFactors_mode0 hr h0
    have ht4 : t < 4 := by rw [hbf] at ht_lt; exact ht_lt
    have hFk' : F[k.1] =
        ([[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1],
          [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1],
          [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
          [4 * r + 3]])[t]'ht4 := by simpa only [hbf] using hFk
    rw [hFk'] at hk
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with ht' | ht' | ht' | ht' <;>
      simp [ht'] at hk
  have hj : r / 3 < E.length := by omega
  set u := (E[r / 3]'hj).1
  set v := (E[r / 3]'hj).2
  have hgr := poljakGadgets_getElem E (r := r) (by rw [length_poljakGadgets]; omega)
  rcases (show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega) with hm | hm | hm
  · have hbm : mode r = if u ∈ S₀ ∧ firstOcc u < r then 1 else 0 := by
      unfold mode poljakBlockMode; simp only [hj, ↓reduceDIte, hm, ↓reduceIte, u]
    have hu_cond : u ∈ S₀ ∧ firstOcc u < r := by
      by_contra h; simp only [h, ↓reduceIte] at hbm; exact hmode_ne0 hbm
    have hmode1 : mode r = 1 := by simp [hbm, hu_cond]
    have hbf := poljakBlockFactors_mode1 hr hmode1
    have ht3 : t < 3 := by rw [hbf] at ht_lt; exact ht_lt
    have hFk' : F[k.1] =
        ([[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1,
           ((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1],
          [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
          [4 * r + 3]])[t]'ht3 := by simpa only [hbf] using hFk
    have ht0 : t = 0 := by
      rw [hFk'] at hk
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht' | ht' | ht'
      · exact ht'
      · simp [ht'] at hk
      · simp [ht'] at hk
    have hFk_val : F[k.1] = [4 * u, 4 * u + 1] := by
      have h := hFk'; simp only [ht0, List.getElem_cons_zero] at h
      rw [h]; simp only [hgr, hm, ↓reduceIte, u]
    obtain ⟨hr0_lt, hj0, ⟨hm0, hu1⟩ | ⟨hm2, hu2⟩⟩ := hfirst_spec u hu_cond.1
    · set r₀ := firstOcc u
      change (E[r₀ / 3]'hj0).1 = u at hu1
      have hr0_mode : mode r₀ = 0 := hmode_first u hu_cond.1
      have hanc := poljakFac_anchor_slice hE hmode hr0_lt hr0_mode
      have hr0_blk := poljakBlockStart_mono E mode (show r₀ + 1 ≤ r by omega)
      have hr0_succ := poljakBlockStart_succ E mode r₀
      have hoff : poljakAnchorOff E S₀ r₀ = 0 := by
        unfold poljakAnchorOff
        simp only [hj0, ↓reduceDIte, hm0, hu1, hu_cond.1, and_self, ↓reduceIte]
      have hg0 := poljakGadgets_getElem E (r := r₀) (by rw [length_poljakGadgets]; omega)
      refine ⟨r₀, hr0_lt, hr0_mode, ?_, ?_⟩
      · change poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 1 < k.1; omega
      change F[k.1] = slice (gadgetString (poljakGadgets E))
        (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀))
        (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 2))
      rw [hoff, Nat.add_zero, hanc.2.2.2.2.2.1, hFk_val]
      simp only [hg0, hm0, ↓reduceIte, hu1]
    · set r₀ := firstOcc u
      change (E[r₀ / 3]'hj0).2 = u at hu2
      have hr0_mode : mode r₀ = 0 := hmode_first u hu_cond.1
      have hanc := poljakFac_anchor_slice hE hmode hr0_lt hr0_mode
      have hr0_blk := poljakBlockStart_mono E mode (show r₀ + 1 ≤ r by omega)
      have hr0_succ := poljakBlockStart_succ E mode r₀
      have hoff : poljakAnchorOff E S₀ r₀ = 1 := by
        unfold poljakAnchorOff
        simp only [hj0, ↓reduceDIte, hm2, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
      have hg0 := poljakGadgets_getElem E (r := r₀) (by rw [length_poljakGadgets]; omega)
      refine ⟨r₀, hr0_lt, hr0_mode, ?_, ?_⟩
      · change poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 1 < k.1; omega
      change F[k.1] = slice (gadgetString (poljakGadgets E))
        (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀))
        (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 2))
      rw [hoff, show poljakBlockStart E mode r₀ + 1 + 2 = poljakBlockStart E mode r₀ + 3 by omega,
        hanc.2.2.2.2.2.2, hFk_val]
      simp only [hg0, hm2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hu2]
  · have hbm : mode r = if u ∉ S₀ then 1 else 0 := by
      unfold mode poljakBlockMode
      simp only [hj, ↓reduceDIte, hm, Nat.one_ne_zero, ↓reduceIte, u]
    have hu_not : u ∉ S₀ := by
      by_contra h; simp only [h, not_true_eq_false, ↓reduceIte] at hbm; exact hmode_ne0 hbm
    have hmode1 : mode r = 1 := by simp [hbm, hu_not]
    have hbf := poljakBlockFactors_mode1 hr hmode1
    have ht3 : t < 3 := by rw [hbf] at ht_lt; exact ht_lt
    have hFk' : F[k.1] =
        ([[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1,
           ((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1],
          [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
          [4 * r + 3]])[t]'ht3 := by simpa only [hbf] using hFk
    have ht0 : t = 0 := by
      rw [hFk'] at hk
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht' | ht' | ht'
      · exact ht'
      · simp [ht'] at hk
      · simp [ht'] at hk
    have hFk_val : F[k.1] = [4 * u + 1, 4 * (r / 3) + 2] := by
      have h := hFk'; simp only [ht0, List.getElem_cons_zero] at h
      rw [h]; simp only [hgr, hm, Nat.one_ne_zero, ↓reduceIte, u]
    set r₀ := r - 1
    have hr0_div : r₀ / 3 = r / 3 := by omega
    have hr0_mod : r₀ % 3 = 0 := by omega
    have hr0_lt : r₀ < 3 * m := by omega
    have hr0_j : r₀ / 3 < E.length := by omega
    have hr0_u : (E[r₀ / 3]'hr0_j).1 = u := by simp only [hr0_div, u]
    have hr0_mode : mode r₀ = 0 := by
      unfold mode poljakBlockMode
      simp only [hr0_j, ↓reduceDIte, hr0_mod, ↓reduceIte, hr0_u, hu_not, false_and]
    have hoff : poljakAnchorOff E S₀ r₀ = 1 := by
      unfold poljakAnchorOff
      simp only [hr0_j, ↓reduceDIte, hr0_mod, hr0_u, hu_not, and_false, ↓reduceIte]
    have hanc := poljakFac_anchor_slice hE hmode hr0_lt hr0_mode
    have hr0_succ := poljakBlockStart_succ E mode r₀
    have hr0_eq : r₀ + 1 = r := by omega
    have hg0 := poljakGadgets_getElem E (r := r₀) (by rw [length_poljakGadgets]; omega)
    refine ⟨r₀, hr0_lt, hr0_mode, ?_, ?_⟩
    · change poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 1 < k.1
      rw [← hr0_eq] at hlo; omega
    change F[k.1] = slice (gadgetString (poljakGadgets E))
      (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀))
      (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 2))
    rw [hoff, show poljakBlockStart E mode r₀ + 1 + 2 = poljakBlockStart E mode r₀ + 3 by omega,
      hanc.2.2.2.2.2.2, hFk_val]
    simp only [hg0, hr0_mod, ↓reduceIte, hr0_div, u]
  · have hbm : mode r = if v ∈ S₀ then (if firstOcc v < r then 2 else 0) else 1 := by
      unfold mode poljakBlockMode
      simp only [hj, ↓reduceDIte, hm, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, v]
    by_cases hv : v ∈ S₀
    · simp only [hv, ↓reduceIte] at hbm
      have hlt : firstOcc v < r := by
        by_contra h; simp only [h, ↓reduceIte] at hbm; exact hmode_ne0 hbm
      have hmode2 : mode r = 2 := by simp only [hbm, hlt, ↓reduceIte]
      have hbf := poljakBlockFactors_mode2 hr hmode2
      have ht3 : t < 3 := by rw [hbf] at ht_lt; exact ht_lt
      have hFk' : F[k.1] =
          ([[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1],
            [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1,
             ((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
            [4 * r + 3]])[t]'ht3 := by simpa only [hbf] using hFk
      have ht1 : t = 1 := by
        rw [hFk'] at hk
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht' | ht' | ht'
        · simp [ht'] at hk
        · exact ht'
        · simp [ht'] at hk
      have hFk_val : F[k.1] = [4 * v, 4 * v + 1] := by
        have h := hFk'; simp only [ht1, List.getElem_cons_succ, List.getElem_cons_zero] at h
        rw [h]; simp only [hgr, hm, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, v]
      obtain ⟨hr0_lt, hj0, ⟨hm0, hv1⟩ | ⟨hm2, hv2⟩⟩ := hfirst_spec v hv
      · set r₀ := firstOcc v
        change (E[r₀ / 3]'hj0).1 = v at hv1
        have hr0_mode : mode r₀ = 0 := hmode_first v hv
        have hanc := poljakFac_anchor_slice hE hmode hr0_lt hr0_mode
        have hr0_blk := poljakBlockStart_mono E mode (show r₀ + 1 ≤ r by omega)
        have hr0_succ := poljakBlockStart_succ E mode r₀
        have hoff : poljakAnchorOff E S₀ r₀ = 0 := by
          unfold poljakAnchorOff
          simp only [hj0, ↓reduceDIte, hm0, hv1, hv, and_self, ↓reduceIte]
        have hg0 := poljakGadgets_getElem E (r := r₀) (by rw [length_poljakGadgets]; omega)
        refine ⟨r₀, hr0_lt, hr0_mode, ?_, ?_⟩
        · change poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 1 < k.1; omega
        change F[k.1] = slice (gadgetString (poljakGadgets E))
          (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀))
          (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 2))
        rw [hoff, Nat.add_zero, hanc.2.2.2.2.2.1, hFk_val]
        simp only [hg0, hm0, ↓reduceIte, hv1]
      · set r₀ := firstOcc v
        change (E[r₀ / 3]'hj0).2 = v at hv2
        have hr0_mode : mode r₀ = 0 := hmode_first v hv
        have hanc := poljakFac_anchor_slice hE hmode hr0_lt hr0_mode
        have hr0_blk := poljakBlockStart_mono E mode (show r₀ + 1 ≤ r by omega)
        have hr0_succ := poljakBlockStart_succ E mode r₀
        have hoff : poljakAnchorOff E S₀ r₀ = 1 := by
          unfold poljakAnchorOff
          simp only [hj0, ↓reduceDIte, hm2, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
        have hg0 := poljakGadgets_getElem E (r := r₀) (by rw [length_poljakGadgets]; omega)
        refine ⟨r₀, hr0_lt, hr0_mode, ?_, ?_⟩
        · change poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 1 < k.1; omega
        change F[k.1] = slice (gadgetString (poljakGadgets E))
          (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀))
          (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 2))
        rw [hoff, show poljakBlockStart E mode r₀ + 1 + 2 = poljakBlockStart E mode r₀ + 3 by omega,
          hanc.2.2.2.2.2.2, hFk_val]
        simp only [hg0, hm2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hv2]
    · simp only [hv, ↓reduceIte] at hbm
      have hmode1 : mode r = 1 := hbm
      have hu : u ∈ S₀ := (hS0_cov ⟨r / 3, hj⟩).elim id (fun h2 => False.elim (hv h2))
      have hbf := poljakBlockFactors_mode1 hr hmode1
      have ht3 : t < 3 := by rw [hbf] at ht_lt; exact ht_lt
      have hFk' : F[k.1] =
          ([[((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).1,
             ((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.1],
            [((poljakGadgets E)[r]'(by rw [length_poljakGadgets]; omega)).2.2],
            [4 * r + 3]])[t]'ht3 := by simpa only [hbf] using hFk
      have ht0 : t = 0 := by
        rw [hFk'] at hk
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht' | ht' | ht'
        · exact ht'
        · simp [ht'] at hk
        · simp [ht'] at hk
      have hFk_val : F[k.1] = [4 * (r / 3) + 2, 4 * v] := by
        have h := hFk'; simp only [ht0, List.getElem_cons_zero] at h
        rw [h]; simp only [hgr, hm, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, v]
      set r₀ := r - 1
      have hr0_div : r₀ / 3 = r / 3 := by omega
      have hr0_mod : r₀ % 3 = 1 := by omega
      have hr0_lt : r₀ < 3 * m := by omega
      have hr0_j : r₀ / 3 < E.length := by omega
      have hr0_u : (E[r₀ / 3]'hr0_j).1 = u := by simp only [hr0_div, u]
      have hr0_mode : mode r₀ = 0 := by
        unfold mode poljakBlockMode
        simp only [hr0_j, ↓reduceDIte, hr0_mod, Nat.one_ne_zero, ↓reduceIte, hr0_u, hu,
          not_true_eq_false]
      have hoff : poljakAnchorOff E S₀ r₀ = 1 := by
        unfold poljakAnchorOff
        simp only [hr0_j, ↓reduceDIte, hr0_mod, Nat.one_ne_zero, false_and, ↓reduceIte]
      have hanc := poljakFac_anchor_slice hE hmode hr0_lt hr0_mode
      have hr0_succ := poljakBlockStart_succ E mode r₀
      have hr0_eq : r₀ + 1 = r := by omega
      have hg0 := poljakGadgets_getElem E (r := r₀) (by rw [length_poljakGadgets]; omega)
      refine ⟨r₀, hr0_lt, hr0_mode, ?_, ?_⟩
      · change poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 1 < k.1
        rw [← hr0_eq] at hlo; omega
      change F[k.1] = slice (gadgetString (poljakGadgets E))
        (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀))
        (factorStarts F (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 2))
      rw [hoff, show poljakBlockStart E mode r₀ + 1 + 2 = poljakBlockStart E mode r₀ + 3 by omega,
        hanc.2.2.2.2.2.2, hFk_val]
      simp only [hg0, hr0_mod, Nat.one_ne_zero, ↓reduceIte, hr0_div, v]

/-- **Truncation-free upper bound from a vertex cover**:
Given a nonempty edge list `E` and a vertex cover `S` of `E`, there exists a factorization `F` and
`ValidReferenceStructure (gadgetString (poljakGadgets E)) F` with `numTypeC = 0` and
`F.length + 2 * E.length ≤ 12 * E.length + S.card`. -/
theorem poljak_upper_of_vertexCover {E : List (ℕ × ℕ)} (hE : E ≠ [])
    {S : Finset ℕ} (hcov : ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) :
    ∃ F : List (List ℕ), ∃ R : ValidReferenceStructure (gadgetString (poljakGadgets E)) F,
      R.numTypeC = 0 ∧ F.length + 2 * E.length ≤ 12 * E.length + S.card := by
  classical
  set m := E.length
  let V_act : Finset ℕ := (E.flatMap fun e => [e.1, e.2]).toFinset
  let S₀ : Finset ℕ := S ∩ V_act
  have hS0_le : S₀.card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  have hS0_cov : ∀ j : Fin m, (E[j.1]).1 ∈ S₀ ∨ (E[j.1]).2 ∈ S₀ := by
    intro j
    have he : E[j.1] ∈ E := List.getElem_mem j.2
    rcases hcov _ he with h1 | h2
    · left; exact Finset.mem_inter.mpr ⟨h1, List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨_, he, List.mem_cons_self⟩)⟩
    · right; exact Finset.mem_inter.mpr ⟨h2, List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨_, he, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  let occs (u : ℕ) : Finset ℕ :=
    (Finset.range (3 * m)).filter fun r =>
      ∃ hj : r / 3 < m,
        (r % 3 = 0 ∧ (E[r / 3]'hj).1 = u) ∨ (r % 3 = 2 ∧ (E[r / 3]'hj).2 = u)
  have hoccs_ne : ∀ u ∈ S₀, (occs u).Nonempty := by
    intro u hu
    have hv := (Finset.mem_inter.mp hu).2
    simp only [V_act, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    obtain ⟨e, he, hve⟩ := hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rcases hve with rfl | rfl
    · refine ⟨3 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      exact ⟨by omega, Or.inl ⟨by omega, by simp [show 3 * j / 3 = j by omega]⟩⟩
    · refine ⟨3 * j + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      exact ⟨by omega, Or.inr ⟨by omega, by simp [show (3 * j + 2) / 3 = j by omega]⟩⟩
  let firstOcc (u : ℕ) : ℕ :=
    if hu : u ∈ S₀ then (occs u).min' (hoccs_ne u hu) else 0
  have hfirst_mem : ∀ u (hu : u ∈ S₀), firstOcc u ∈ occs u := fun u hu => by
    simp only [firstOcc, hu, ↓reduceDIte]; exact Finset.min'_mem _ _
  have hfirst_le : ∀ u (hu : u ∈ S₀) r, r ∈ occs u → firstOcc u ≤ r := fun u hu r hr => by
    simp only [firstOcc, hu, ↓reduceDIte]; exact Finset.min'_le _ r hr
  have hfirst_spec : ∀ u ∈ S₀, firstOcc u < 3 * m ∧
      ∃ hj : firstOcc u / 3 < m,
        (firstOcc u % 3 = 0 ∧ (E[firstOcc u / 3]'hj).1 = u) ∨
        (firstOcc u % 3 = 2 ∧ (E[firstOcc u / 3]'hj).2 = u) := fun u hu => by
    have hm := Finset.mem_filter.mp (hfirst_mem u hu)
    exact ⟨Finset.mem_range.mp hm.1, hm.2⟩
  set mode := poljakBlockMode E S₀ firstOcc
  set F := poljakFac E mode
  have hmode : ∀ r, mode r = 0 ∨ mode r = 1 ∨ mode r = 2 := poljakBlockMode_le2 E S₀ firstOcc
  have hF_fac := poljakFac_isFactorization hE hmode
  have href_of_gt1 := poljak_upper_ref_of_gt1 hE hS0_cov hfirst_spec
  let ref : Fin F.length → FactorRef := fun k =>
    if hk : 1 < F[k.1].length then
      let r₀ := (href_of_gt1 k hk).choose
      .typeA (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀)
        (poljakBlockStart E mode r₀ + poljakAnchorOff E S₀ r₀ + 1)
    else .typeA 0 0
  let R : ValidReferenceStructure (gadgetString (poljakGadgets E)) F :=
    { isFac := hF_fac
      ref := ref
      ref_valid := fun k hk => by
        simp only [ref, hk, ↓reduceDIte]
        have hsp := (href_of_gt1 k hk).choose_spec
        exact ⟨by omega, hsp.2.2.1, hsp.2.2.2⟩
      laminar := fun u₁ v₁ u₂ v₂ h1 h2 => by
        have hchar : ∀ u v, refCharIntervals F ref u v →
            ∃ r₀ < 3 * m, u = 4 * r₀ + poljakAnchorOff E S₀ r₀ ∧
              v = 4 * r₀ + poljakAnchorOff E S₀ r₀ + 2 := by
          intro u v hci
          obtain ⟨a, b, hleaf, rfl, rfl⟩ := (refCharIntervals_iff _ _ _ _).mp hci
          obtain ⟨k, hk, hm⟩ := (refLeafIntervals_iff _ _ _ _).mp hleaf
          simp only [ref, hk, ↓reduceDIte] at hm
          rcases hm with ⟨rfl, rfl⟩
          set r₀ := (href_of_gt1 k hk).choose
          have hsp := (href_of_gt1 k hk).choose_spec
          have hanc := poljakFac_anchor_slice hE hmode hsp.1 hsp.2.1
          rcases poljakAnchorOff_le1 E S₀ r₀ with h0 | h1'
          · refine ⟨r₀, hsp.1, ?_, ?_⟩
            · rw [h0, Nat.add_zero, Nat.add_zero]; exact hanc.2.1
            · rw [h0, Nat.add_zero, Nat.add_zero]
              simpa only [show poljakBlockStart E mode r₀ + 1 + 1 =
                poljakBlockStart E mode r₀ + 2 by omega] using hanc.2.2.2.1
          · refine ⟨r₀, hsp.1, ?_, ?_⟩
            · rw [h1']; exact hanc.2.2.1
            · rw [h1']
              simpa only [show poljakBlockStart E mode r₀ + 1 + 1 + 1 =
                poljakBlockStart E mode r₀ + 3 by omega,
                show 4 * r₀ + 1 + 2 = 4 * r₀ + 3 by omega] using hanc.2.2.2.2.1
        obtain ⟨r₁, _, rfl, rfl⟩ := hchar u₁ v₁ h1
        obtain ⟨r₂, _, rfl, rfl⟩ := hchar u₂ v₂ h2
        have hle1 : poljakAnchorOff E S₀ r₁ ≤ 1 := by
          rcases poljakAnchorOff_le1 E S₀ r₁ with h | h <;> omega
        have hle2 : poljakAnchorOff E S₀ r₂ ≤ 1 := by
          rcases poljakAnchorOff_le1 E S₀ r₂ with h | h <;> omega
        rw [ParseTree.nonCrossing_iff]
        by_cases heq : r₁ = r₂
        · subst heq; omega
        · rcases Nat.lt_or_gt_of_ne heq with hlt | hlt <;> omega
      typeB_not_mem := fun k hk hB => by
        simp only [ref, hk, ↓reduceDIte] at hB; cases hB
      depth := fun k => if F[k.1].length = 1 then 0 else 1
      depth_one := fun k hk => by simp [hk]
      depth_gt := fun k hk t ht1 ht2 => by
        have hne1 : F[k.1].length ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        simp only [ref, hk, ↓reduceDIte, FactorRef.leftIdx_typeA,
          FactorRef.rightIdx_typeA] at ht1 ht2
        set r₀ := (href_of_gt1 k hk).choose
        have hsp := (href_of_gt1 k hk).choose_spec
        have hbf := poljakBlockFactors_mode0 hsp.1 hsp.2.1
        have hblen : (poljakBlockFactors E mode r₀).length = 4 := by rw [hbf]; rfl
        have hle1 : poljakAnchorOff E S₀ r₀ ≤ 1 := by
          rcases poljakAnchorOff_le1 E S₀ r₀ with h | h <;> omega
        have hFt_len : F[t.1].length = 1 := by
          set off := t.1 - poljakBlockStart E mode r₀
          have hoff_lt : off < (poljakBlockFactors E mode r₀).length := by omega
          have hFt : F[poljakBlockStart E mode r₀ + off]'(by
              have := poljakBlockStart_succ E mode r₀
              have := poljakBlockStart_mono E mode (show r₀ + 1 ≤ 3 * m by omega)
              change poljakBlockStart E mode r₀ + off < poljakBlockStart E mode (3 * m); omega) =
              (poljakBlockFactors E mode r₀)[off]'hoff_lt := poljakFac_get_block hsp.1 hoff_lt
          have hFt' : F[t.1] = (poljakBlockFactors E mode r₀)[off]'hoff_lt := by
            have heq : poljakBlockStart E mode r₀ + off = t.1 := by omega
            simpa only [heq] using hFt
          have hlen1 : ((poljakBlockFactors E mode r₀)[off]'hoff_lt).length = 1 := by
            have hall : ∀ x ∈ poljakBlockFactors E mode r₀, x.length = 1 := by
              rw [hbf]; simp
            exact hall _ (List.getElem_mem hoff_lt)
          rw [hFt', hlen1]
        simp [hFt_len] }
  have hnumC : R.numTypeC = 0 := by
    rw [ValidReferenceStructure.numTypeC_eq_card]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ => ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hk
    simp only [R, ref, hk, ↓reduceDIte, FactorRef.isTypeC_typeA]; decide
  have hF_card : F.length +
      (Finset.univ.filter fun r : Fin (3 * m) => mode r.1 ≠ 0).card = 12 * m :=
    poljakFac_card_eq (E := E) hmode
  have hsaved_ge := poljak_upper_saved_bound S₀ hS0_cov firstOcc
    (fun u hu => (hfirst_spec u hu).1)
    (fun u hu j heq => hfirst_le u hu (3 * j.1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨by omega, Or.inl ⟨by omega,
        by simp [show 3 * j.1 / 3 = j.1 by omega, heq]⟩⟩⟩))
    (fun u hu j heq => hfirst_le u hu (3 * j.1 + 2) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨by omega, Or.inr ⟨by omega,
        by simp [show (3 * j.1 + 2) / 3 = j.1 by omega, heq]⟩⟩⟩))
    mode
    (fun j hu hlt => by
      unfold mode poljakBlockMode
      have hdiv : 3 * j.1 / 3 = j.1 := by omega
      have hmod : 3 * j.1 % 3 = 0 := by omega
      simp only [hdiv, j.2, ↓reduceDIte, hmod, ↓reduceIte, hu, hlt, and_self]; decide)
    (fun j hu => by
      unfold mode poljakBlockMode
      have hdiv : (3 * j.1 + 1) / 3 = j.1 := by omega
      have hmod : (3 * j.1 + 1) % 3 = 1 := by omega
      simp only [hdiv, j.2, ↓reduceDIte, hmod, Nat.one_ne_zero, ↓reduceIte, hu]; decide)
    (fun j hv hlt => by
      unfold mode poljakBlockMode
      have hdiv : (3 * j.1 + 2) / 3 = j.1 := by omega
      have hmod : (3 * j.1 + 2) % 3 = 2 := by omega
      simp only [hdiv, j.2, ↓reduceDIte, hmod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        ↓reduceIte, hv, hlt]; decide)
    (fun j hv => by
      unfold mode poljakBlockMode
      have hdiv : (3 * j.1 + 2) / 3 = j.1 := by omega
      have hmod : (3 * j.1 + 2) % 3 = 2 := by omega
      simp only [hdiv, j.2, ↓reduceDIte, hmod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        ↓reduceIte, hv]; decide)
  have hsaved_ge' : 2 * m ≤
      (Finset.univ.filter fun r : Fin (3 * m) => mode r.1 ≠ 0).card + S₀.card := by
    convert hsaved_ge using 2
  exact ⟨F, R, hnumC, by omega⟩

end UpperConstruction

end Papers.arxiv_2509_11602
