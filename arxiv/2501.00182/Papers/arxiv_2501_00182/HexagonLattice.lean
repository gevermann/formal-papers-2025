module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.HexagonTiling

/-!
# Hexagonal Axial Lattice and Shift Enumeration for Odd `Λ = 2m + 1`

Formalization of the axial coordinate bijection, `60°` lattice rotation identities, and general
odd-`Λ = 2m + 1 ≥ 3` shift enumeration (`hexShifts0`, `hexShifts`) from the final paragraph of
Section 3 of Irina Nizhnik, *Deterministic diffusion in dynamical systems with a tiled phase space*
(`arXiv:2501.00182v1`, lines 283–284), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `pqToUV`, `uvToPQ`, `uvToPQ_pqToUV`, `pqToUV_uvToPQ`, `pqToUV_sub_mod_three`,
  `hexCenter_eq_uv`, `hexCenter_fst_eq_uv`, `hexCenter_snd_eq_uv`, `pqToUV_hexLatticeRot60`,
  `hexCenter_hexLatticeRot60`, `hexCenter_add_uv`:
  Axial coordinate bijection on the hexagonal center lattice and its `60°` rotation laws.
* `hexDiagLower`, `hexDiagUpper`, `hexShifts0`, `hexShifts`, `hexShifts0_length`,
  `hexShifts_length`, `hexShifts0_nodup`, `hexShifts_nodup`:
  Exact enumeration of the `(2m + 1)^2` lattice-sector shifts into which sector `s` expands under
  `hexMap (2 * m + 1)`.

## Source correspondence

* Section 3 (final paragraph, lines 283–284): hexagonal axial lattice coordinates and the
  `(2m + 1)^2` shift decomposition for odd `Λ = 2m + 1 ≥ 3`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

/-! ### 1. Axial Coordinates and `60°` Lattice Rotation -/

/-- Axial lattice coordinates `(u, v) ∈ ℤ × ℤ` (`u ≡ v (mod 3)`) of the `(p, q)`-th regular
hexagon center. -/
def pqToUV (p q : ℤ) : ℤ × ℤ :=
  let k : ℤ := if Even p then 0 else 1
  let n : ℤ := p / 2
  (q - 3 * n - k, q + 3 * n + 2 * k)

/-- Inverse axial map recovering `(p, q)` from `(u, v)` with `u ≡ v (mod 3)`. -/
def uvToPQ (u v : ℤ) : ℤ × ℤ :=
  let p : ℤ := (v - u) / 3
  let k : ℤ := if Even p then 0 else 1
  (p, (u + v - k) / 2)

theorem pqToUV_def (p q : ℤ) :
    pqToUV p q =
      let k : ℤ := if Even p then 0 else 1
      let n : ℤ := p / 2
      (q - 3 * n - k, q + 3 * n + 2 * k) := by
  dsimp [pqToUV]

theorem uvToPQ_def (u v : ℤ) :
    uvToPQ u v =
      let p : ℤ := (v - u) / 3
      let k : ℤ := if Even p then 0 else 1
      (p, (u + v - k) / 2) := by
  dsimp [uvToPQ]

private lemma odd_two_mul_add_one' (n : ℤ) : ¬ Even (2 * n + 1) := by
  intro ⟨k, hk⟩; omega

@[simp]
theorem uvToPQ_pqToUV (p q : ℤ) : uvToPQ (pqToUV p q).1 (pqToUV p q).2 = (p, q) := by
  rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩
  · rw [← two_mul] at hp; subst hp
    have hd : (2 * n) / 2 = n := by omega
    have hmod : (q + 3 * n - (q - 3 * n)) / 3 = 2 * n := by omega
    have hev : Even (2 * n) := even_two_mul n
    dsimp [pqToUV, uvToPQ]
    simp only [hd, mul_zero, sub_zero, add_zero, hmod, hev, ↓reduceIte]
    ext; · rfl
    · omega
  · subst hp
    have hd : (2 * n + 1) / 2 = n := by omega
    have hmod : (q + 3 * n + 2 * 1 - (q - 3 * n - 1)) / 3 = 2 * n + 1 := by omega
    have hodd : ¬ Even (2 * n + 1) := odd_two_mul_add_one' n
    dsimp [pqToUV, uvToPQ]
    simp only [hodd, ↓reduceIte, hd, mul_one]
    rw [show (q + 3 * n + 2 - (q - 3 * n - 1)) / 3 = 2 * n + 1 from hmod]
    simp only [hodd, ↓reduceIte]
    ext; · rfl
    · omega

theorem pqToUV_uvToPQ {u v : ℤ} (h : (u - v) % 3 = 0) :
    pqToUV (uvToPQ u v).1 (uvToPQ u v).2 = (u, v) := by
  set p := (v - u) / 3
  have hp3 : 3 * p = v - u := by omega
  rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩
  · rw [← two_mul] at hp
    have hd : p / 2 = n := by omega
    have hev : Even p := by rw [hp]; exact even_two_mul n
    dsimp [uvToPQ, pqToUV]
    rw [ite_eq_left_iff.mpr fun ha ↦ absurd hev ha, sub_zero]
    have hpn : (v - u) / 3 / 2 = n := hd
    rw [hpn]
    ext <;> dsimp <;> omega
  · have hd : p / 2 = n := by omega
    have hodd : ¬ Even p := by rw [hp]; exact odd_two_mul_add_one' n
    dsimp [uvToPQ, pqToUV]
    rw [ite_eq_right_iff.mpr fun ha ↦ absurd ha hodd]
    have hpn : (v - u) / 3 / 2 = n := hd
    rw [hpn]
    ext <;> dsimp <;> omega

theorem pqToUV_sub_mod_three (p q : ℤ) :
    ((pqToUV p q).1 - (pqToUV p q).2) % 3 = 0 := by
  rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩
  · rw [← two_mul] at hp; subst hp
    dsimp [pqToUV]; simp only [even_two_mul, ↓reduceIte]; omega
  · subst hp; have hodd := odd_two_mul_add_one' n
    dsimp [pqToUV]; simp only [hodd, ↓reduceIte]; omega

theorem hexCenter_eq_uv (p q : ℤ) :
    let uv := pqToUV p q
    hexCenter p q =
      (((uv.2 - uv.1 : ℤ) : ℝ) / 1,
       3 * ((uv.1 + uv.2 : ℤ) : ℝ) * triThirdHeight) := by
  rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩
  · rw [← two_mul] at hp; subst hp; have hd : (2 * n) / 2 = n := by omega
    dsimp only [pqToUV]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul n) h), hd]
    ext <;> dsimp
    · rw [hexCenter_fst, div_one]
      exact_mod_cast (by omega : 3 * (2 * n) = (q + 3 * n + 2 * 0) - (q - 3 * n - 0))
    · rw [hexCenter_snd, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul n) h)]
      push_cast; ring
  · subst hp; have hd : (2 * n + 1) / 2 = n := by omega
    have hodd := odd_two_mul_add_one' n
    dsimp only [pqToUV]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), hd]
    ext <;> dsimp
    · rw [hexCenter_fst, div_one]
      exact_mod_cast
        (by omega : 3 * (2 * n + 1) = (q + 3 * n + 2 * 1) - (q - 3 * n - 1))
    · rw [hexCenter_snd, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
      push_cast; ring

theorem hexCenter_fst_eq_uv (p q : ℤ) :
    (hexCenter p q).1 = ((pqToUV p q).2 - (pqToUV p q).1 : ℤ) := by
  have h := congrArg Prod.fst (hexCenter_eq_uv p q)
  simpa using h

theorem hexCenter_snd_eq_uv (p q : ℤ) :
    (hexCenter p q).2 = 3 * (((pqToUV p q).1 + (pqToUV p q).2 : ℤ) : ℝ) * triThirdHeight :=
  congrArg Prod.snd (hexCenter_eq_uv p q)

theorem pqToUV_hexLatticeRot60 (p q : ℤ) :
    pqToUV (hexLatticeRot60 (p, q)).1 (hexLatticeRot60 (p, q)).2 =
      ((pqToUV p q).1 + (pqToUV p q).2, -(pqToUV p q).1) := by
  have hrot : hexLatticeRot60 (p, q) =
      uvToPQ ((pqToUV p q).1 + (pqToUV p q).2) (-(pqToUV p q).1) := by
    rw [hexLatticeRot60_def]
    rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩
    · rw [← two_mul] at hp; subst hp; have hd : (2 * n) / 2 = n := by omega
      dsimp only [pqToUV, uvToPQ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul n) h), hd]
      set r : ℤ := q - n
      have hsub_eq : (-(q - 3 * n - 0) - (q - 3 * n - 0 + (q + 3 * n + 2 * 0))) / 3 = -r := by
        omega
      rw [hsub_eq]
      have hk0 : (if Even (-r) then (0 : ℤ) else 1) = (-r) % 2 := by
        rcases Int.even_or_odd (-r) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hev : Even (-r) := by rw [ht, ← two_mul]; exact even_two_mul t
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]; omega
        · have hodd := odd_two_mul_add_one' t
          have hno : ¬ Even (-r) := by rw [ht]; exact hodd
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]; omega
      rw [hk0]; ext; · omega
      · omega
    · subst hp; have hd : (2 * n + 1) / 2 = n := by omega
      have hodd := odd_two_mul_add_one' n
      dsimp only [pqToUV, uvToPQ]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), hd]
      set r : ℤ := q - n
      have hsub_eq : (-(q - 3 * n - 1) - (q - 3 * n - 1 + (q + 3 * n + 2 * 1))) / 3 = -r := by
        omega
      rw [hsub_eq]
      have hk0 : (if Even (-r) then (0 : ℤ) else 1) = (-r) % 2 := by
        rcases Int.even_or_odd (-r) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hev : Even (-r) := by rw [ht, ← two_mul]; exact even_two_mul t
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]; omega
        · have hodd2 := odd_two_mul_add_one' t
          have hno : ¬ Even (-r) := by rw [ht]; exact hodd2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]; omega
      rw [hk0]; ext; · omega
      · omega
  rw [hrot]
  exact pqToUV_uvToPQ (by have := pqToUV_sub_mod_three p q; omega)

theorem hexCenter_hexLatticeRot60 (pq : ℤ × ℤ) :
    let x := hexCenter pq.1 pq.2
    hexCenter (hexLatticeRot60 pq).1 (hexLatticeRot60 pq).2 =
      ((1 / 2 : ℝ) * x.1 - (3 / 2 : ℝ) * triThirdHeight * x.2,
       (3 / 2 : ℝ) * triThirdHeight * x.1 + (1 / 2 : ℝ) * x.2) := by
  rcases pq with ⟨p, q⟩
  have htri : triThirdHeight ^ 2 = 1 / 3 := triThirdHeight_sq
  have huv := pqToUV_hexLatticeRot60 p q
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg Prod.snd huv
  dsimp only at h1 h2
  ext
  · rw [hexCenter_fst_eq_uv, h1, h2, hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
    push_cast
    rw [show (3 / 2 : ℝ) * triThirdHeight * (3 * (((pqToUV p q).1 : ℝ) + ((pqToUV p q).2 : ℝ)) *
        triThirdHeight) =
      (9 / 2 : ℝ) * (((pqToUV p q).1 : ℝ) + ((pqToUV p q).2 : ℝ)) * triThirdHeight ^ 2 by ring,
      htri]
    ring
  · rw [hexCenter_snd_eq_uv, h1, h2, hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
    push_cast; ring

theorem hexCenter_add_uv {p q dp dq p' q' : ℤ}
    (h1 : (pqToUV p' q').1 = (pqToUV p q).1 + (pqToUV dp dq).1)
    (h2 : (pqToUV p' q').2 = (pqToUV p q).2 + (pqToUV dp dq).2) :
    hexCenter p' q' =
      ((hexCenter p q).1 + (hexCenter dp dq).1, (hexCenter p q).2 + (hexCenter dp dq).2) := by
  ext
  · rw [hexCenter_fst_eq_uv, hexCenter_fst_eq_uv, hexCenter_fst_eq_uv, h1, h2]
    push_cast; ring
  · rw [hexCenter_snd_eq_uv, hexCenter_snd_eq_uv, hexCenter_snd_eq_uv, h1, h2]
    push_cast; ring

/-! ### 2. Shift Enumeration for Odd `Λ = 2m + 1` -/

/-- Lower-left sub-triangle shifts on diagonal `a + b = d` for sector `0`. -/
def hexDiagLower (d : ℕ) : List ((ℤ × ℤ) × Fin 6) :=
  (List.range (d + 1)).map fun a ↦
    let b : ℕ := d - a
    if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ a b, 0)
    else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 2)
    else (uvToPQ (a + 1) b, 4)

theorem hexDiagLower_def (d : ℕ) :
    hexDiagLower d =
      (List.range (d + 1)).map fun a ↦
        let b : ℕ := d - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ a b, 0)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 2)
        else (uvToPQ (a + 1) b, 4) := by
  dsimp [hexDiagLower]

/-- Upper-right sub-triangle shifts on diagonal `a + b = d` for sector `0`. -/
def hexDiagUpper (d : ℕ) : List ((ℤ × ℤ) × Fin 6) :=
  (List.range (d + 1)).map fun a ↦
    let b : ℕ := d - a
    if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a + 1) (b + 1), 3)
    else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 1)
    else (uvToPQ (a + 1) b, 5)

theorem hexDiagUpper_def (d : ℕ) :
    hexDiagUpper d =
      (List.range (d + 1)).map fun a ↦
        let b : ℕ := d - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a + 1) (b + 1), 3)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 1)
        else (uvToPQ (a + 1) b, 5) := by
  dsimp [hexDiagUpper]

/-- Complete list of `(2m + 1)^2` lattice-sector shifts into which sector `0` expands under
`hexMap (2 * m + 1)`. -/
def hexShifts0 (m : ℕ) : List ((ℤ × ℤ) × Fin 6) :=
  (List.range (2 * m + 1)).flatMap hexDiagLower ++
    (List.range (2 * m)).flatMap hexDiagUpper

theorem hexShifts0_def (m : ℕ) :
    hexShifts0 m =
      (List.range (2 * m + 1)).flatMap hexDiagLower ++
        (List.range (2 * m)).flatMap hexDiagUpper := by
  dsimp [hexShifts0]

theorem hexShifts0_one_eq :
    hexShifts0 1 =
      [((0, 0), 0), ((0, 1), 4), ((0, 1), 2), ((1, 1), 2), ((0, 1), 0),
       ((-1, 1), 4), ((0, 1), 3), ((0, 1), 5), ((0, 1), 1)] := by
  decide

theorem hexShifts0_one_perm : (hexShifts0 1).Perm hex3Shifts0 := by
  rw [hexShifts0_one_eq, hex3Shifts0_def, List.perm_iff_count]
  intro x
  by_cases hx : x ∈ [((0, 0), 0), ((0, 1), 3), ((0, 1), 2), ((0, 1), 4),
      ((-1, 1), 4), ((1, 1), 2), ((0, 1), 1), ((0, 1), 0), ((0, 1), 5)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h1 : x ∉ [((0, 0), 0), ((0, 1), 4), ((0, 1), 2), ((1, 1), 2), ((0, 1), 0),
        ((-1, 1), 4), ((0, 1), 3), ((0, 1), 5), ((0, 1), 1)] := fun h ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hx
      tauto
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr hx]

/-- Lattice-sector shifts for sector `s : Fin 6` generated by `s`-fold `60°` rotation of
`hexShifts0 m`. -/
def hexShifts (m : ℕ) (s : Fin 6) : List ((ℤ × ℤ) × Fin 6) :=
  (hexShifts0 m).map (Nat.iterate hexShiftStep s.val)

theorem hexShifts_def (m : ℕ) (s : Fin 6) :
    hexShifts m s = (hexShifts0 m).map (Nat.iterate hexShiftStep s.val) := by
  dsimp [hexShifts]

private lemma sum_range_succ_id' (n : ℕ) :
    2 * (∑ d ∈ Finset.range n, (d + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem hexShifts0_length (m : ℕ) : (hexShifts0 m).length = (2 * m + 1) ^ 2 := by
  have hlen : ∀ (n : ℕ) (f : ℕ → List ((ℤ × ℤ) × Fin 6)),
      (∀ d, (f d).length = d + 1) →
      ((List.range n).flatMap f).length = ∑ d ∈ Finset.range n, (d + 1) := by
    intro n f hf
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
        hf k, Finset.sum_range_succ]
  have h1 := hlen (2 * m + 1) hexDiagLower (fun d ↦ by simp [hexDiagLower])
  have h2 := hlen (2 * m) hexDiagUpper (fun d ↦ by simp [hexDiagUpper])
  rw [hexShifts0, List.length_append, h1, h2]
  have s1 := sum_range_succ_id' (2 * m + 1)
  have s2 := sum_range_succ_id' (2 * m)
  nlinarith

theorem hexShifts_length (m : ℕ) (s : Fin 6) : (hexShifts m s).length = (2 * m + 1) ^ 2 := by
  rw [hexShifts, List.length_map, hexShifts0_length]

/-- Membership characterization for lower-left sub-triangle shifts on diagonal `d`. -/
theorem mem_hexDiagLower_iff {d : ℕ} {x : (ℤ × ℤ) × Fin 6} :
    x ∈ hexDiagLower d ↔ ∃ a ≤ d,
      (if ((a : ℤ) - ((d - a : ℕ) : ℤ)) % 3 = 0 then (uvToPQ (a : ℤ) ((d - a : ℕ) : ℤ), 0)
       else if ((a : ℤ) - ((d - a : ℕ) : ℤ)) % 3 = 1 then
         (uvToPQ (a : ℤ) (((d - a : ℕ) : ℤ) + 1), 2)
       else (uvToPQ ((a : ℤ) + 1) ((d - a : ℕ) : ℤ), 4)) = x := by
  simp [hexDiagLower]

/-- Membership characterization for upper-right sub-triangle shifts on diagonal `d`. -/
theorem mem_hexDiagUpper_iff {d : ℕ} {x : (ℤ × ℤ) × Fin 6} :
    x ∈ hexDiagUpper d ↔ ∃ a ≤ d,
      (if ((a : ℤ) - ((d - a : ℕ) : ℤ)) % 3 = 0 then
         (uvToPQ ((a : ℤ) + 1) (((d - a : ℕ) : ℤ) + 1), 3)
       else if ((a : ℤ) - ((d - a : ℕ) : ℤ)) % 3 = 1 then
         (uvToPQ (a : ℤ) (((d - a : ℕ) : ℤ) + 1), 1)
       else (uvToPQ ((a : ℤ) + 1) ((d - a : ℕ) : ℤ), 5)) = x := by
  simp [hexDiagUpper]

/-- Axial coordinate properties of the `a`-th item in `hexDiagLower d`. -/
theorem hexDiagLower_item_prop {d a : ℕ} (ha : a ≤ d) :
    let b : ℕ := d - a
    let item : (ℤ × ℤ) × Fin 6 :=
      if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a : ℤ) (b : ℤ), 0)
      else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 2)
      else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 4)
    let uv := pqToUV item.1.1 item.1.2
    (item.2 = 0 ∨ item.2 = 2 ∨ item.2 = 4) ∧
    uv.1 + uv.2 = (if item.2 = 0 then (d : ℤ) else d + 1) ∧
    (0 ≤ uv.1 ∧ 0 ≤ uv.2) ∧
    (item.2 = 0 → uv = ((a : ℤ), ((d - a : ℕ) : ℤ))) ∧
    (item.2 = 2 → uv = ((a : ℤ), ((d - a : ℕ) : ℤ) + 1)) ∧
    (item.2 = 4 → uv = ((a : ℤ) + 1, ((d - a : ℕ) : ℤ))) := by
  set b : ℕ := d - a
  have hab : (a : ℤ) + (b : ℤ) = d := by exact_mod_cast Nat.add_sub_cancel' ha
  dsimp only
  by_cases h0 : ((a : ℤ) - (b : ℤ)) % 3 = 0
  · have huv : pqToUV (uvToPQ (a : ℤ) (b : ℤ)).1 (uvToPQ (a : ℤ) (b : ℤ)).2 =
        ((a : ℤ), (b : ℤ)) := pqToUV_uvToPQ h0
    have h2ne : (0 : Fin 6) ≠ 2 := by decide
    have h4ne : (0 : Fin 6) ≠ 4 := by decide
    have h_it : (if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a : ℤ) (b : ℤ), (0 : Fin 6))
      else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 2)
      else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 4)) = (uvToPQ (a : ℤ) (b : ℤ), 0) :=
      ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)
    rw [h_it]
    refine ⟨Or.inl rfl, ?_, ?_, fun _ ↦ huv, fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp only; rw [huv]; simp only [↓reduceIte]; omega
    · dsimp only; rw [huv]; exact ⟨by omega, by omega⟩
    · exact absurd h h2ne
    · exact absurd h h4ne
  · by_cases h1 : ((a : ℤ) - (b : ℤ)) % 3 = 1
    · have hm : ((a : ℤ) - ((b : ℤ) + 1)) % 3 = 0 := by omega
      have huv : pqToUV (uvToPQ (a : ℤ) ((b : ℤ) + 1)).1 (uvToPQ (a : ℤ) ((b : ℤ) + 1)).2 =
          ((a : ℤ), (b : ℤ) + 1) := pqToUV_uvToPQ hm
      have h0ne : (2 : Fin 6) ≠ 0 := by decide
      have h4ne : (2 : Fin 6) ≠ 4 := by decide
      have h_it : (if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a : ℤ) (b : ℤ), (0 : Fin 6))
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 2)
        else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 4)) = (uvToPQ (a : ℤ) ((b : ℤ) + 1), 2) := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      rw [h_it]
      refine ⟨Or.inr (Or.inl rfl), ?_, ?_, fun h ↦ ?_, fun _ ↦ huv, fun h ↦ ?_⟩
      · dsimp only; rw [huv]; simp only [h0ne, ↓reduceIte]; omega
      · dsimp only; rw [huv]; exact ⟨by omega, by omega⟩
      · exact absurd h h0ne
      · exact absurd h h4ne
    · have hm : (((a : ℤ) + 1) - (b : ℤ)) % 3 = 0 := by omega
      have huv : pqToUV (uvToPQ ((a : ℤ) + 1) (b : ℤ)).1 (uvToPQ ((a : ℤ) + 1) (b : ℤ)).2 =
          ((a : ℤ) + 1, (b : ℤ)) := pqToUV_uvToPQ hm
      have h0ne : (4 : Fin 6) ≠ 0 := by decide
      have h2ne : (4 : Fin 6) ≠ 2 := by decide
      have h_it : (if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a : ℤ) (b : ℤ), (0 : Fin 6))
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 2)
        else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 4)) = (uvToPQ ((a : ℤ) + 1) (b : ℤ), 4) := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      rw [h_it]
      refine ⟨Or.inr (Or.inr rfl), ?_, ?_, fun h ↦ ?_, fun h ↦ ?_, fun _ ↦ huv⟩
      · dsimp only; rw [huv]; simp only [h0ne, ↓reduceIte]; omega
      · dsimp only; rw [huv]; exact ⟨by omega, by omega⟩
      · exact absurd h h0ne
      · exact absurd h h2ne

/-- Axial coordinate properties of the `a`-th item in `hexDiagUpper d`. -/
theorem hexDiagUpper_item_prop {d a : ℕ} (ha : a ≤ d) :
    let b : ℕ := d - a
    let item : (ℤ × ℤ) × Fin 6 :=
      if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ ((a : ℤ) + 1) ((b : ℤ) + 1), 3)
      else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 1)
      else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 5)
    let uv := pqToUV item.1.1 item.1.2
    (item.2 = 3 ∨ item.2 = 1 ∨ item.2 = 5) ∧
    uv.1 + uv.2 = (if item.2 = 3 then (d : ℤ) + 2 else d + 1) ∧
    (0 ≤ uv.1 ∧ 0 ≤ uv.2) ∧
    (item.2 = 3 → uv = ((a : ℤ) + 1, ((d - a : ℕ) : ℤ) + 1)) ∧
    (item.2 = 1 → uv = ((a : ℤ), ((d - a : ℕ) : ℤ) + 1)) ∧
    (item.2 = 5 → uv = ((a : ℤ) + 1, ((d - a : ℕ) : ℤ))) := by
  set b : ℕ := d - a
  have hab : (a : ℤ) + (b : ℤ) = d := by exact_mod_cast Nat.add_sub_cancel' ha
  dsimp only
  by_cases h0 : ((a : ℤ) - (b : ℤ)) % 3 = 0
  · have hm : (((a : ℤ) + 1) - ((b : ℤ) + 1)) % 3 = 0 := by omega
    have huv : pqToUV (uvToPQ ((a : ℤ) + 1) ((b : ℤ) + 1)).1
          (uvToPQ ((a : ℤ) + 1) ((b : ℤ) + 1)).2 =
        ((a : ℤ) + 1, (b : ℤ) + 1) := pqToUV_uvToPQ hm
    have h1ne : (3 : Fin 6) ≠ 1 := by decide
    have h5ne : (3 : Fin 6) ≠ 5 := by decide
    have h_it : (if ((a : ℤ) - (b : ℤ)) % 3 = 0 then
          (uvToPQ ((a : ℤ) + 1) ((b : ℤ) + 1), (3 : Fin 6))
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 1)
        else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 5)) =
        (uvToPQ ((a : ℤ) + 1) ((b : ℤ) + 1), 3) :=
      ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)
    rw [h_it]
    refine ⟨Or.inl rfl, ?_, ?_, fun _ ↦ huv, fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp only; rw [huv]; simp only [↓reduceIte]; omega
    · dsimp only; rw [huv]; exact ⟨by omega, by omega⟩
    · exact absurd h h1ne
    · exact absurd h h5ne
  · by_cases h1 : ((a : ℤ) - (b : ℤ)) % 3 = 1
    · have hm : ((a : ℤ) - ((b : ℤ) + 1)) % 3 = 0 := by omega
      have huv : pqToUV (uvToPQ (a : ℤ) ((b : ℤ) + 1)).1 (uvToPQ (a : ℤ) ((b : ℤ) + 1)).2 =
          ((a : ℤ), (b : ℤ) + 1) := pqToUV_uvToPQ hm
      have h3ne : (1 : Fin 6) ≠ 3 := by decide
      have h5ne : (1 : Fin 6) ≠ 5 := by decide
      have h_it : (if ((a : ℤ) - (b : ℤ)) % 3 = 0 then
            (uvToPQ ((a : ℤ) + 1) ((b : ℤ) + 1), (3 : Fin 6))
          else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 1)
          else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 5)) =
          (uvToPQ (a : ℤ) ((b : ℤ) + 1), 1) := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      rw [h_it]
      refine ⟨Or.inr (Or.inl rfl), ?_, ?_, fun h ↦ ?_, fun _ ↦ huv, fun h ↦ ?_⟩
      · dsimp only; rw [huv]; simp only [h3ne, ↓reduceIte]; omega
      · dsimp only; rw [huv]; exact ⟨by omega, by omega⟩
      · exact absurd h h3ne
      · exact absurd h h5ne
    · have hm : (((a : ℤ) + 1) - (b : ℤ)) % 3 = 0 := by omega
      have huv : pqToUV (uvToPQ ((a : ℤ) + 1) (b : ℤ)).1 (uvToPQ ((a : ℤ) + 1) (b : ℤ)).2 =
          ((a : ℤ) + 1, (b : ℤ)) := pqToUV_uvToPQ hm
      have h3ne : (5 : Fin 6) ≠ 3 := by decide
      have h1ne : (5 : Fin 6) ≠ 1 := by decide
      have h_it : (if ((a : ℤ) - (b : ℤ)) % 3 = 0 then
            (uvToPQ ((a : ℤ) + 1) ((b : ℤ) + 1), (3 : Fin 6))
          else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ (a : ℤ) ((b : ℤ) + 1), 1)
          else (uvToPQ ((a : ℤ) + 1) (b : ℤ), 5)) =
          (uvToPQ ((a : ℤ) + 1) (b : ℤ), 5) := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      rw [h_it]
      refine ⟨Or.inr (Or.inr rfl), ?_, ?_, fun h ↦ ?_, fun h ↦ ?_, fun _ ↦ huv⟩
      · dsimp only; rw [huv]; simp only [h3ne, ↓reduceIte]; omega
      · dsimp only; rw [huv]; exact ⟨by omega, by omega⟩
      · exact absurd h h3ne
      · exact absurd h h1ne

private lemma hexDiagLower_nodup (d : ℕ) : (hexDiagLower d).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a₁ ha₁ a₂ ha₂ heq
  rw [List.mem_range, Nat.lt_succ_iff] at ha₁ ha₂
  have p₁ := hexDiagLower_item_prop ha₁
  have p₂ := hexDiagLower_item_prop ha₂
  have h1 := congrArg Prod.snd heq
  dsimp only at h1
  rcases p₁.1 with h0 | h2 | h4
  · rw [h0] at h1
    have h0' := p₂.2.2.2.1 h1.symm
    have h0₀ := p₁.2.2.2.1 h0
    have huf := congrArg Prod.fst
      (h0₀.symm.trans ((congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq).trans h0'))
    exact_mod_cast (by omega : (a₁ : ℤ) = (a₂ : ℤ))
  · rw [h2] at h1
    have h2' := p₂.2.2.2.2.1 h1.symm
    have h2₀ := p₁.2.2.2.2.1 h2
    have huf := congrArg Prod.fst
      (h2₀.symm.trans ((congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq).trans h2'))
    exact_mod_cast (by omega : (a₁ : ℤ) = (a₂ : ℤ))
  · rw [h4] at h1
    have h4' := p₂.2.2.2.2.2 h1.symm
    have h4₀ := p₁.2.2.2.2.2 h4
    have huf := congrArg Prod.fst
      (h4₀.symm.trans ((congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq).trans h4'))
    exact_mod_cast (by omega : (a₁ : ℤ) = (a₂ : ℤ))

private lemma hexDiagUpper_nodup (d : ℕ) : (hexDiagUpper d).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a₁ ha₁ a₂ ha₂ heq
  rw [List.mem_range, Nat.lt_succ_iff] at ha₁ ha₂
  have p₁ := hexDiagUpper_item_prop ha₁
  have p₂ := hexDiagUpper_item_prop ha₂
  have h1 := congrArg Prod.snd heq
  dsimp only at h1
  rcases p₁.1 with h3 | h1s | h5
  · rw [h3] at h1
    have h3' := p₂.2.2.2.1 h1.symm
    have h3₀ := p₁.2.2.2.1 h3
    have huf := congrArg Prod.fst
      (h3₀.symm.trans ((congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq).trans h3'))
    exact_mod_cast (by omega : (a₁ : ℤ) = (a₂ : ℤ))
  · rw [h1s] at h1
    have h1' := p₂.2.2.2.2.1 h1.symm
    have h1₀ := p₁.2.2.2.2.1 h1s
    have huf := congrArg Prod.fst
      (h1₀.symm.trans ((congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq).trans h1'))
    exact_mod_cast (by omega : (a₁ : ℤ) = (a₂ : ℤ))
  · rw [h5] at h1
    have h5' := p₂.2.2.2.2.2 h1.symm
    have h5₀ := p₁.2.2.2.2.2 h5
    have huf := congrArg Prod.fst
      (h5₀.symm.trans ((congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq).trans h5'))
    exact_mod_cast (by omega : (a₁ : ℤ) = (a₂ : ℤ))

theorem hexShifts0_nodup (m : ℕ) : (hexShifts0 m).Nodup := by
  have hl : ((List.range (2 * m + 1)).flatMap hexDiagLower).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun d _ ↦ hexDiagLower_nodup d, ?_⟩
    exact List.Pairwise.imp_of_mem (fun {d₁ d₂} _ _ hne ↦ by
      intro x hx₁ hx₂
      rcases mem_hexDiagLower_iff.mp hx₁ with ⟨a₁, ha₁, rfl⟩
      rcases mem_hexDiagLower_iff.mp hx₂ with ⟨a₂, ha₂, heq⟩
      have p₁ := hexDiagLower_item_prop ha₁
      have p₂ := hexDiagLower_item_prop ha₂
      have hs := congrArg Prod.snd heq
      have hsum := congrArg (fun z ↦ (pqToUV z.1.1 z.1.2).1 + (pqToUV z.1.1 z.1.2).2) heq
      rw [p₁.2.1, p₂.2.1, hs] at hsum
      split_ifs at hsum <;> omega) List.nodup_range
  have hu : ((List.range (2 * m)).flatMap hexDiagUpper).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun d _ ↦ hexDiagUpper_nodup d, ?_⟩
    exact List.Pairwise.imp_of_mem (fun {d₁ d₂} _ _ hne ↦ by
      intro x hx₁ hx₂
      rcases mem_hexDiagUpper_iff.mp hx₁ with ⟨a₁, ha₁, rfl⟩
      rcases mem_hexDiagUpper_iff.mp hx₂ with ⟨a₂, ha₂, heq⟩
      have p₁ := hexDiagUpper_item_prop ha₁
      have p₂ := hexDiagUpper_item_prop ha₂
      have hs := congrArg Prod.snd heq
      have hsum := congrArg (fun z ↦ (pqToUV z.1.1 z.1.2).1 + (pqToUV z.1.1 z.1.2).2) heq
      rw [p₁.2.1, p₂.2.1, hs] at hsum
      split_ifs at hsum <;> omega) List.nodup_range
  refine List.nodup_append.mpr ⟨hl, hu, ?_⟩
  intro x hx₁ y hx₂ hxy
  subst hxy
  rw [List.mem_flatMap] at hx₁ hx₂
  rcases hx₁ with ⟨d₁, _, hx₁⟩; rcases hx₂ with ⟨d₂, _, hx₂⟩
  rcases mem_hexDiagLower_iff.mp hx₁ with ⟨a₁, ha₁, rfl⟩
  rcases mem_hexDiagUpper_iff.mp hx₂ with ⟨a₂, ha₂, heq⟩
  have p₁ := hexDiagLower_item_prop ha₁
  have p₂ := hexDiagUpper_item_prop ha₂
  have hs := congrArg Prod.snd heq
  rcases p₁.1 with h | h | h <;> rcases p₂.1 with h' | h' | h' <;> rw [h, h'] at hs <;> cases hs

private lemma hexShiftStep_inj : Function.Injective hexShiftStep := by
  intro ⟨⟨p₁, q₁⟩, s₁⟩ ⟨⟨p₂, q₂⟩, s₂⟩ h
  rw [hexShiftStep_def, hexShiftStep_def] at h
  have h1 := pqToUV_hexLatticeRot60 p₁ q₁
  have h2 := pqToUV_hexLatticeRot60 p₂ q₂
  have hpq : hexLatticeRot60 (p₁, q₁) = hexLatticeRot60 (p₂, q₂) := congrArg Prod.fst h
  have hs : s₁ + 1 = s₂ + 1 := congrArg Prod.snd h
  have hs_eq : s₁ = s₂ := by
    have : (s₁ + 1) - 1 = (s₂ + 1) - 1 := congrArg (fun x ↦ x - 1) hs
    simpa using this
  have huv := congrArg (fun pq ↦ pqToUV pq.1 pq.2) hpq
  rw [h1, h2] at huv
  have hp1_1 : (pqToUV p₁ q₁).1 = (pqToUV p₂ q₂).1 := by
    have hfst := congrArg Prod.fst huv
    have hsnd := congrArg Prod.snd huv
    dsimp only at hfst hsnd; omega
  have hp1_2 : (pqToUV p₁ q₁).2 = (pqToUV p₂ q₂).2 := by
    have hfst := congrArg Prod.fst huv
    have hsnd := congrArg Prod.snd huv
    dsimp only at hfst hsnd; omega
  have heq := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) (Prod.ext hp1_1 hp1_2)
  rw [uvToPQ_pqToUV, uvToPQ_pqToUV] at heq
  exact Prod.ext heq hs_eq

theorem hexShifts_nodup (m : ℕ) (s : Fin 6) : (hexShifts m s).Nodup :=
  (hexShifts0_nodup m).map (hexShiftStep_inj.iterate s.val)

end Papers.arxiv_2501_00182

end
