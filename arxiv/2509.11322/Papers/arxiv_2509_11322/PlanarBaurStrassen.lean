module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.MultiOutput
public import Papers.arxiv_2509_11322.PlanarFanIn
public import Papers.arxiv_2509_11322.Planarization

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Read-Once Baur–Strassen Differentiation and Crossover-Mechanism Obstructions

Formalizes reverse-mode Baur–Strassen differentiation on read-once planar circuits
(`multi-op.tex:159-164`):

* `baurStrassen_of_fanInOutTwo` and `baurStrassen_readOnce_planar_quadratic`: unconditional
  `O(C_p^r(f))` read-once differentiation and its `O(C_p^r(f)²)` planarization via
  `planarization_circuit`.
* `card_edgeFinset_le_two_mul_sub_four_of_triangleFree`, `k33_not_planar`,
  `grid_prism_not_planar`, `crossover_forward_backward_cycle_obstruction`, and
  `arithCircuit_no_forward_backward_crossover`: compiling Lean obstructions showing why the
  `multi-op.tex:163-164` mirror-image + crossover-gadget mechanism cannot eliminate
  forward-backward crossings without introducing directed cycles.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity
open Cslib.Complexity.Graph
open Cslib.Complexity.Graph.RotationSystem
open MvPolynomial Finset

section PlanarBaurStrassen

variable {F : Type*} [Field F]

/-! ### 2. Read-Once Baur–Strassen Differentiation (`O(s)` General, `O(s²)` Planar) -/

/-- Reverse-mode Baur–Strassen differentiation on any fan-in-2, fan-out-2 read-once circuit `Φ` of
size `s` computing `f = Φ.gatePoly o`: produces a fan-in-2 read-once circuit `Φ_BS` of size
`4 * s + 1` simultaneously computing `(∂_{x_1} f, ..., ∂_{x_n} f)`. -/
theorem baurStrassen_of_fanInOutTwo {n : ℕ} (Φ : ArithCircuit F (Fin n))
    (hfio : Φ.IsFanInOutTwo) (hro : Φ.IsReadOnce) (o : Fin Φ.size) :
    ∃ Φ_BS : ArithCircuit F (Fin n),
      Φ_BS.size = 4 * Φ.size + 1 ∧
      Φ_BS.IsFanInTwo ∧
      Φ_BS.IsReadOnce ∧
      Φ_BS.ComputesTuple (fun j : Fin n => MvPolynomial.pderiv j (Φ.gatePoly o)) := by
  classical
  let s := Φ.size
  have hfi : ∀ v : Fin s, (Φ.inEdges v).card ≤ 2 :=
    ((Φ.isFanInOutTwo_iff).mp hfio).1
  have hfo : ∀ v : Fin s, (Finset.univ.filter fun p : Fin s => v ∈ Φ.inEdges p).card ≤ 2 := by
    intro v
    have heq : (Finset.univ.filter fun p : Fin s => v ∈ Φ.inEdges p) = Φ.outEdges v := by
      ext p; simp [Φ.mem_outEdges_iff]
    rw [heq]
    exact ((Φ.isFanInOutTwo_iff).mp hfio).2 v
  let parList (v : Fin s) : List (Fin s) :=
    (Finset.univ.filter fun p : Fin s => v ∈ Φ.inEdges p).toList
  have hpar_len : ∀ v : Fin s, (parList v).length ≤ 2 := fun v => by
    simpa [parList] using hfo v
  have hpar_nd : ∀ v : Fin s, (parList v).Nodup := fun v => Finset.nodup_toList _
  have hpar_mem : ∀ v p : Fin s, p ∈ parList v ↔ v ∈ Φ.inEdges p := fun v p => by
    simp [parList]
  -- Sibling of `v` inside `p` (when `v ∈ Φ.inEdges p` and `Φ.inEdges p` has a second distinct
  -- gate).
  let sibOf (v p : Fin s) : Option (Fin s) :=
    ((Φ.inEdges p).erase v).toList.head?
  have hsib_spec : ∀ v p : Fin s, v ∈ Φ.inEdges p →
      match sibOf v p with
      | none => Φ.inEdges p = {v}
      | some u => u ≠ v ∧ Φ.inEdges p = {v, u} := by
    intro v p hv
    have hcard : ((Φ.inEdges p).erase v).card ≤ 1 := by
      have h1 := Finset.card_erase_of_mem hv
      have h2 := hfi p
      omega
    cases hs : sibOf v p with
    | none =>
      have hemp : ((Φ.inEdges p).erase v).toList = [] := List.head?_eq_none_iff.mp hs
      have hemp' : (Φ.inEdges p).erase v = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := Finset.mem_toList.mpr hx; rw [hemp] at this; cases this
      ext x; simp only [Finset.mem_singleton]
      constructor
      · intro hx; by_contra hne
        exact Finset.notMem_empty x (hemp' ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)
      · rintro rfl; exact hv
    | some u =>
      have hu_mem : u ∈ (Φ.inEdges p).erase v :=
        Finset.mem_toList.mp (List.mem_of_head? hs)
      obtain ⟨huv, hup⟩ := Finset.mem_erase.mp hu_mem
      refine ⟨huv, ?_⟩
      have heq_er : (Φ.inEdges p).erase v = {u} := by
        have hsub : {u} ⊆ (Φ.inEdges p).erase v := Finset.singleton_subset_iff.mpr hu_mem
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right; exact Finset.mem_singleton.mp (heq_er ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩)
      · rintro (rfl | rfl)
        · exact hv
        · exact hup
  -- Gate indices in `Φ_BS` of size `4 * s + 1`:
  -- * `0 .. s - 1`: forward copy of `Φ`
  -- * `s`: shared `.const 0`
  -- * for `r < s` (representing gate `v = s - 1 - r`):
  --   * `s + 1 + 3 * r + 0`: parent-0 contribution
  --   * `s + 1 + 3 * r + 1`: parent-1 contribution
  --   * `s + 1 + 3 * r + 2`: `D(v)` (`.const 1` if `v = o`, else sum of the two contributions).
  let sz := 4 * s + 1
  let fwdIdx (v : Fin s) : Fin sz := ⟨v.val, by dsimp [sz]; omega⟩
  let zeroIdx : Fin sz := ⟨s, by dsimp [sz]; omega⟩
  let revIdx (v : Fin s) : ℕ := s - 1 - v.val
  let t0Idx (v : Fin s) : Fin sz := ⟨s + 1 + 3 * revIdx v, by dsimp [sz, revIdx]; omega⟩
  let t1Idx (v : Fin s) : Fin sz := ⟨s + 1 + 3 * revIdx v + 1, by dsimp [sz, revIdx]; omega⟩
  let dIdx (v : Fin s) : Fin sz := ⟨s + 1 + 3 * revIdx v + 2, by dsimp [sz, revIdx]; omega⟩
  let termGate (v : Fin s) (k : ℕ) : GateLabel F (Fin n) :=
    match (parList v)[k]? with
    | none => .const 0
    | some p =>
      match Φ.gate p with
      | .add => .add
      | .mul => match sibOf v p with | some _ => .mul | none => .add
      | _ => .const 0
  let termIn (v : Fin s) (k : ℕ) : Finset (Fin sz) :=
    match (parList v)[k]? with
    | none => ∅
    | some p =>
      match Φ.gate p with
      | .add => {dIdx p}
      | .mul => match sibOf v p with | some u => {dIdx p, fwdIdx u} | none => {dIdx p}
      | _ => ∅
  let termWeight (v : Fin s) (k : ℕ) (a : Fin sz) : F :=
    match (parList v)[k]? with
    | none => 1
    | some p =>
      match Φ.gate p with
      | .add => Φ.wireWeight v p
      | .mul =>
        match sibOf v p with
        | some u => if a = dIdx p then Φ.wireWeight v p * Φ.wireWeight u p else 1
        | none => Φ.wireWeight v p
      | _ => 1
  have htermIn_card : ∀ (v : Fin s) (k : ℕ), (termIn v k).card ≤ 2 := fun v k => by
    dsimp only [termIn]
    cases hp : (parList v)[k]? with
    | none => simp
    | some p =>
      simp only
      cases hg : Φ.gate p with
      | add => simp
      | mul =>
        simp only
        cases hs : sibOf v p with
        | none => simp
        | some u => exact Finset.card_le_two
      | var _ => simp
      | const _ => simp
  have htermGate_ne_var : ∀ (v : Fin s) (k : ℕ) (x : Fin n), termGate v k ≠ .var x := by
    intro v k x
    dsimp only [termGate]
    cases hp : (parList v)[k]? with
    | none => simp
    | some p =>
      simp only
      cases hg : Φ.gate p with
      | add => simp
      | mul => simp only; cases sibOf v p <;> simp
      | var _ => simp
      | const _ => simp
  let Φ_BS : ArithCircuit F (Fin n) :=
    { size := sz
      gate := fun z =>
        if h1 : z.val < s then Φ.gate ⟨z.val, h1⟩
        else if h2 : z.val = s then .const 0
        else
          let idx := z.val - (s + 1)
          let r := idx / 3
          let v : Fin s := ⟨s - 1 - r, by have hz := z.isLt; dsimp [sz] at hz; omega⟩
          if idx % 3 = 0 then termGate v 0
          else if idx % 3 = 1 then termGate v 1
          else if v = o then .const 1 else .add
      inEdges := fun z =>
        if h1 : z.val < s then (Φ.inEdges ⟨z.val, h1⟩).image fwdIdx
        else if h2 : z.val = s then ∅
        else
          let idx := z.val - (s + 1)
          let r := idx / 3
          let v : Fin s := ⟨s - 1 - r, by have hz := z.isLt; dsimp [sz] at hz; omega⟩
          if idx % 3 = 0 then termIn v 0
          else if idx % 3 = 1 then termIn v 1
          else if v = o then ∅ else {t0Idx v, t1Idx v}
      wireWeight := fun a z =>
        if h1 : z.val < s then
          if ha : a.val < s then Φ.wireWeight ⟨a.val, ha⟩ ⟨z.val, h1⟩ else 1
        else if h2 : z.val = s then 1
        else
          let idx := z.val - (s + 1)
          let r := idx / 3
          let v : Fin s := ⟨s - 1 - r, by have hz := z.isLt; dsimp [sz] at hz; omega⟩
          if idx % 3 = 0 then termWeight v 0 a
          else if idx % 3 = 1 then termWeight v 1 a
          else 1
      acyclic := fun z a ha => by
        dsimp only at ha
        split_ifs at ha with h1 h2 h3 h4 h5
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
          exact Fin.lt_def.mpr (by dsimp [fwdIdx]; exact Fin.lt_def.mp (Φ.acyclic _ _ hu))
        · exact (Finset.notMem_empty _ ha).elim
        · let v : Fin s := ⟨s - 1 - (z.val - (s + 1)) / 3, by
            have hz := z.isLt; dsimp [sz] at hz; omega⟩
          change a ∈ termIn v 0 at ha
          dsimp only [termIn] at ha
          cases hp : (parList v)[0]? with
          | none => rw [hp] at ha; exact (Finset.notMem_empty _ ha).elim
          | some p =>
            have hvp : v ∈ Φ.inEdges p := (hpar_mem v p).mp (List.mem_of_getElem? hp)
            have hlt_vp : v.val < p.val := Fin.lt_def.mp (Φ.acyclic p v hvp)
            have hdp_lt : (dIdx p).val < z.val := by
              dsimp [dIdx, revIdx, v] at hlt_vp ⊢; omega
            rw [hp] at ha; dsimp only at ha; cases hg : Φ.gate p with
            | var _ => rw [hg] at ha; exact (Finset.notMem_empty _ ha).elim
            | const _ => rw [hg] at ha; exact (Finset.notMem_empty _ ha).elim
            | add =>
              rw [hg] at ha; dsimp only at ha
              rw [Finset.mem_singleton.mp ha]; exact Fin.lt_def.mpr hdp_lt
            | mul =>
              rw [hg] at ha; dsimp only at ha
              cases hs : sibOf v p with
              | none =>
                rw [hs] at ha; dsimp only at ha
                rw [Finset.mem_singleton.mp ha]; exact Fin.lt_def.mpr hdp_lt
              | some u =>
                rw [hs] at ha; dsimp only at ha
                rcases Finset.mem_insert.mp ha with rfl | h'
                · exact Fin.lt_def.mpr hdp_lt
                · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp [fwdIdx]; omega)
        · let v : Fin s := ⟨s - 1 - (z.val - (s + 1)) / 3, by
            have hz := z.isLt; dsimp [sz] at hz; omega⟩
          change a ∈ termIn v 1 at ha
          dsimp only [termIn] at ha
          cases hp : (parList v)[1]? with
          | none => rw [hp] at ha; exact (Finset.notMem_empty _ ha).elim
          | some p =>
            have hvp : v ∈ Φ.inEdges p := (hpar_mem v p).mp (List.mem_of_getElem? hp)
            have hlt_vp : v.val < p.val := Fin.lt_def.mp (Φ.acyclic p v hvp)
            have hdp_lt : (dIdx p).val < z.val := by
              dsimp [dIdx, revIdx, v] at hlt_vp ⊢; omega
            rw [hp] at ha; dsimp only at ha; cases hg : Φ.gate p with
            | var _ => rw [hg] at ha; exact (Finset.notMem_empty _ ha).elim
            | const _ => rw [hg] at ha; exact (Finset.notMem_empty _ ha).elim
            | add =>
              rw [hg] at ha; dsimp only at ha
              rw [Finset.mem_singleton.mp ha]; exact Fin.lt_def.mpr hdp_lt
            | mul =>
              rw [hg] at ha; dsimp only at ha
              cases hs : sibOf v p with
              | none =>
                rw [hs] at ha; dsimp only at ha
                rw [Finset.mem_singleton.mp ha]; exact Fin.lt_def.mpr hdp_lt
              | some u =>
                rw [hs] at ha; dsimp only at ha
                rcases Finset.mem_insert.mp ha with rfl | h'
                · exact Fin.lt_def.mpr hdp_lt
                · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp [fwdIdx]; omega)
        · exact (Finset.notMem_empty _ ha).elim
        · rcases Finset.mem_insert.mp ha with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp [t0Idx, revIdx]; omega)
          · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp [t1Idx, revIdx]; omega)
      input_inEdges_empty := fun z hz => by
        dsimp only at hz ⊢
        split_ifs at hz ⊢ with h1 h2 h3 h4 h5
        · rw [Φ.input_inEdges_empty ⟨z.val, h1⟩ hz, Finset.image_empty]
        · rfl
        · let v : Fin s := ⟨s - 1 - (z.val - (s + 1)) / 3, by
            have hzlt := z.isLt; dsimp [sz] at hzlt; omega⟩
          change termIn v 0 = ∅
          dsimp only [termGate] at hz; dsimp only [termIn]
          cases hp : (parList v)[0]? with
          | none => rfl
          | some p =>
            rw [hp] at hz; dsimp only at hz ⊢; cases hg : Φ.gate p with
            | var _ => rfl
            | const _ => rfl
            | add => rw [hg] at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            | mul =>
              rw [hg] at hz; dsimp only at hz
              cases hs : sibOf v p <;> rw [hs] at hz <;>
                rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · let v : Fin s := ⟨s - 1 - (z.val - (s + 1)) / 3, by
            have hzlt := z.isLt; dsimp [sz] at hzlt; omega⟩
          change termIn v 1 = ∅
          dsimp only [termGate] at hz; dsimp only [termIn]
          cases hp : (parList v)[1]? with
          | none => rfl
          | some p =>
            rw [hp] at hz; dsimp only at hz ⊢; cases hg : Φ.gate p with
            | var _ => rfl
            | const _ => rfl
            | add => rw [hg] at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            | mul =>
              rw [hg] at hz; dsimp only at hz
              cases hs : sibOf v p <;> rw [hs] at hz <;>
                rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · rfl
        · rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
  have hBS_fi : Φ_BS.IsFanInTwo := (Φ_BS.isFanInTwo_iff).mpr fun z => by
    dsimp only [Φ_BS]
    split_ifs with h1 h2 h3 h4 h5
    · exact Finset.card_image_le.trans (hfi _)
    · simp
    · exact htermIn_card _ 0
    · exact htermIn_card _ 1
    · simp
    · exact Finset.card_le_two
  have hBS_ro : Φ_BS.IsReadOnce := by
    rw [Φ_BS.isReadOnce_iff]
    intro x z1 z2 hz1 hz2
    have hvar : ∀ z : Fin Φ_BS.size, Φ_BS.gate z = .var x →
        ∃ h : z.val < s, Φ.gate ⟨z.val, h⟩ = .var x := by
      intro z hz
      dsimp only [Φ_BS] at hz
      split_ifs at hz with h1 h2 h3 h4 h5
      · exact ⟨h1, hz⟩
      · exact absurd hz (htermGate_ne_var _ 0 x)
      · exact absurd hz (htermGate_ne_var _ 1 x)
    obtain ⟨h1, hg1⟩ := hvar z1 hz1
    obtain ⟨h2, hg2⟩ := hvar z2 hz2
    have heq := (Φ.isReadOnce_iff.mp hro) x ⟨z1.val, h1⟩ ⟨z2.val, h2⟩ hg1 hg2
    exact Fin.ext (congrArg (Fin.val : Fin s → ℕ) heq)
  -- Forward copy correctness: `Φ_BS.gatePoly (fwdIdx v) = Φ.gatePoly v`.
  have hfwd_inj : Function.Injective fwdIdx := fun a b h =>
    Fin.ext (by simpa [fwdIdx] using congrArg Fin.val h)
  have hfwd : ∀ k (v : Fin s), v.val < k → Φ_BS.gatePoly (fwdIdx v) = Φ.gatePoly v := by
    intro k; induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      cases hgv : Φ.gate v with
      | var x =>
        rw [Φ.gatePoly_var hgv]
        exact Φ_BS.gatePoly_var (by dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt]; exact hgv)
      | const c =>
        rw [Φ.gatePoly_const hgv]
        exact Φ_BS.gatePoly_const (by dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt]; exact hgv)
      | add =>
        have hg : Φ_BS.gate (fwdIdx v) = .add := by
          dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt]; exact hgv
        have hin : Φ_BS.inEdges (fwdIdx v) = (Φ.inEdges v).image fwdIdx := by
          dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt]
        rw [Φ_BS.gatePoly_add hg, Φ.gatePoly_add hgv, hin,
          Finset.sum_image (fun _ _ _ _ h => hfwd_inj h)]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hlt : u.val < k := by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega
        have hw : Φ_BS.wireWeight (fwdIdx u) (fwdIdx v) = Φ.wireWeight u v := by
          dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt, ite_eq_left u.isLt]
        rw [hw, ih u hlt]
      | mul =>
        have hg : Φ_BS.gate (fwdIdx v) = .mul := by
          dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt]; exact hgv
        have hin : Φ_BS.inEdges (fwdIdx v) = (Φ.inEdges v).image fwdIdx := by
          dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt]
        rw [Φ_BS.gatePoly_mul hg, Φ.gatePoly_mul hgv, hin,
          Finset.prod_image (fun _ _ _ _ h => hfwd_inj h)]
        refine Finset.prod_congr rfl fun u hu => ?_
        have hlt : u.val < k := by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega
        have hw : Φ_BS.wireWeight (fwdIdx u) (fwdIdx v) = Φ.wireWeight u v := by
          dsimp [Φ_BS, fwdIdx]; rw [dite_eq_left v.isLt, ite_eq_left u.isLt]
        rw [hw, ih u hlt]
  have hzero : Φ_BS.gatePoly zeroIdx = 0 := by
    rw [Φ_BS.gatePoly_const (c := 0)]
    · exact map_zero C
    · dsimp [Φ_BS, zeroIdx]; rw [dite_eq_right (by omega), dite_eq_left rfl]
  -- Local edge derivative `localDeriv v p` for `v ∈ Φ.inEdges p`.
  let localDeriv (v p : Fin s) : MvPolynomial (Fin n) F :=
    match Φ.gate p with
    | .add => C (Φ.wireWeight v p)
    | .mul =>
      match sibOf v p with
      | some u => C (Φ.wireWeight v p * Φ.wireWeight u p) * Φ.gatePoly u
      | none => C (Φ.wireWeight v p)
    | _ => 0
  -- Chain rule at a single non-leaf gate `p`.
  have hchain_gate : ∀ (j : Fin n) (p : Fin s),
      (Φ.gate p = .add ∨ Φ.gate p = .mul) →
      MvPolynomial.pderiv j (Φ.gatePoly p) =
        ∑ v ∈ Φ.inEdges p, localDeriv v p * MvPolynomial.pderiv j (Φ.gatePoly v) := by
    intro j p hgp
    rcases hgp with hgp | hgp
    · rw [Φ.gatePoly_add hgp, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pderiv_C_mul]; simp [localDeriv, hgp]
    · rw [Φ.gatePoly_mul hgp]
      by_cases hemp : Φ.inEdges p = ∅
      · rw [hemp, Finset.prod_empty, Finset.sum_empty]
        have : (1 : MvPolynomial (Fin n) F) = C 1 := (map_one C).symm
        rw [this, pderiv_C]
      · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hs0 := hsib_spec v0 p hv0
        cases hsb0 : sibOf v0 p with
        | none =>
          rw [hsb0] at hs0
          rw [hs0, Finset.prod_singleton, Finset.sum_singleton, pderiv_C_mul]
          simp [localDeriv, hgp, hsb0]
        | some u0 =>
          rw [hsb0] at hs0
          obtain ⟨hu0v0, hpair⟩ := hs0
          have hsbu0 : sibOf u0 p = some v0 := by
            have her : (Φ.inEdges p).erase u0 = {v0} := by
              rw [hpair]; ext x
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, h2 | h2⟩
                · exact h2
                · exact absurd h2 h1
              · rintro rfl; exact ⟨hu0v0.symm, Or.inl rfl⟩
            simp [sibOf, her]
          rw [hpair, Finset.prod_pair hu0v0.symm, Finset.sum_pair hu0v0.symm, pderiv_mul,
            pderiv_C_mul, pderiv_C_mul]
          simp only [localDeriv, hgp, hsb0, hsbu0, map_mul]
          ring
  -- Evaluate `t0Idx v`, `t1Idx v`, and `dIdx v`.
  have ht_eval : ∀ (v : Fin s) (k : ℕ) (hk : k < 2),
      let z : Fin sz := if k = 0 then t0Idx v else t1Idx v
      Φ_BS.gatePoly z =
        match (parList v)[k]? with
        | none => 0
        | some p => Φ_BS.gatePoly (dIdx p) * localDeriv v p := by
    intro v k hk z
    have hzv : z.val = s + 1 + 3 * revIdx v + k := by
      dsimp only [z]
      split_ifs with h0
      · dsimp only [t0Idx]; omega
      · dsimp only [t1Idx]; omega
    have hdiv : (z.val - (s + 1)) / 3 = revIdx v := by omega
    have hmod : (z.val - (s + 1)) % 3 = k := by omega
    have hveq : (⟨s - 1 - (z.val - (s + 1)) / 3, by dsimp [sz] at z; omega⟩ : Fin s) = v :=
      Fin.ext (by dsimp [revIdx] at hdiv ⊢; omega)
    have hk01 : k = 0 ∨ k = 1 := by omega
    have hgate_z : Φ_BS.gate z = termGate v k := by
      dsimp only [Φ_BS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rcases hk01 with hk0 | hk1
      · simp only [hmod, hk0, hveq, ↓reduceIte]
      · simp only [hmod, hk1, hveq, Nat.one_ne_zero, ↓reduceIte]
    have hin_z : Φ_BS.inEdges z = termIn v k := by
      dsimp only [Φ_BS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rcases hk01 with hk0 | hk1
      · simp only [hmod, hk0, hveq, ↓reduceIte]
      · simp only [hmod, hk1, hveq, Nat.one_ne_zero, ↓reduceIte]
    have hw_z : ∀ a, Φ_BS.wireWeight a z = termWeight v k a := fun a => by
      dsimp only [Φ_BS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rcases hk01 with hk0 | hk1
      · simp only [hmod, hk0, hveq, ↓reduceIte]
      · simp only [hmod, hk1, hveq, Nat.one_ne_zero, ↓reduceIte]
    cases hp : (parList v)[k]? with
    | none =>
      rw [Φ_BS.gatePoly_const (c := 0)]
      · exact map_zero C
      · rw [hgate_z]; simp [termGate, hp]
    | some p =>
      cases hgp : Φ.gate p with
      | var x =>
        rw [Φ_BS.gatePoly_const (c := 0)]
        · simp [localDeriv, hgp]
        · rw [hgate_z]; simp [termGate, hp, hgp]
      | const c =>
        rw [Φ_BS.gatePoly_const (c := 0)]
        · simp [localDeriv, hgp]
        · rw [hgate_z]; simp [termGate, hp, hgp]
      | add =>
        have hg : Φ_BS.gate z = .add := by rw [hgate_z]; simp [termGate, hp, hgp]
        have hin : Φ_BS.inEdges z = {dIdx p} := by rw [hin_z]; simp [termIn, hp, hgp]
        have hw : Φ_BS.wireWeight (dIdx p) z = Φ.wireWeight v p := by
          rw [hw_z]; simp [termWeight, hp, hgp]
        rw [Φ_BS.gatePoly_add hg, hin, Finset.sum_singleton, hw]
        simp [localDeriv, hgp, mul_comm]
      | mul =>
        cases hs : sibOf v p with
        | none =>
          have hg : Φ_BS.gate z = .add := by rw [hgate_z]; simp [termGate, hp, hgp, hs]
          have hin : Φ_BS.inEdges z = {dIdx p} := by rw [hin_z]; simp [termIn, hp, hgp, hs]
          have hw : Φ_BS.wireWeight (dIdx p) z = Φ.wireWeight v p := by
            rw [hw_z]; simp [termWeight, hp, hgp, hs]
          rw [Φ_BS.gatePoly_add hg, hin, Finset.sum_singleton, hw]
          simp [localDeriv, hgp, hs, mul_comm]
        | some u =>
          have hne : dIdx p ≠ fwdIdx u := fun h => by
            have := congrArg Fin.val h; dsimp [dIdx, fwdIdx] at this; omega
          have hg : Φ_BS.gate z = .mul := by rw [hgate_z]; simp [termGate, hp, hgp, hs]
          have hin : Φ_BS.inEdges z = {dIdx p, fwdIdx u} := by
            rw [hin_z]; simp [termIn, hp, hgp, hs]
          have hw1 : Φ_BS.wireWeight (dIdx p) z = Φ.wireWeight v p * Φ.wireWeight u p := by
            rw [hw_z]; simp [termWeight, hp, hgp, hs]
          have hw2 : Φ_BS.wireWeight (fwdIdx u) z = 1 := by
            rw [hw_z]; simp [termWeight, hp, hgp, hs, hne.symm]
          rw [Φ_BS.gatePoly_mul hg, hin, Finset.prod_pair hne, hw1, hw2, map_one, one_mul,
            hfwd s u u.isLt]
          simp only [localDeriv, hgp, hs]; ring
  have hd_eval : ∀ v : Fin s,
      Φ_BS.gatePoly (dIdx v) =
        if v = o then 1
        else ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p),
          Φ_BS.gatePoly (dIdx p) * localDeriv v p := by
    intro v
    have hdiv : ((dIdx v).val - (s + 1)) / 3 = revIdx v := by dsimp [dIdx]; omega
    have hmod : ((dIdx v).val - (s + 1)) % 3 = 2 := by dsimp [dIdx]; omega
    have hveq : (⟨s - 1 - ((dIdx v).val - (s + 1)) / 3,
        by dsimp [sz] at *; omega⟩ : Fin s) = v :=
      Fin.ext (by dsimp [revIdx] at hdiv ⊢; omega)
    by_cases hvo : v = o
    · rw [ite_eq_left hvo]
      have hg : Φ_BS.gate (dIdx v) = .const 1 := by
        dsimp only [Φ_BS]
        rw [dite_eq_right (by dsimp [dIdx]; omega), dite_eq_right (by dsimp [dIdx]; omega)]
        simp only [hmod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [hveq, ite_eq_left hvo]
      rw [Φ_BS.gatePoly_const hg, map_one]
    · rw [ite_eq_right hvo]
      have hg : Φ_BS.gate (dIdx v) = .add := by
        dsimp only [Φ_BS]
        rw [dite_eq_right (by dsimp [dIdx]; omega), dite_eq_right (by dsimp [dIdx]; omega)]
        simp only [hmod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [hveq, ite_eq_right hvo]
      have hin : Φ_BS.inEdges (dIdx v) = {t0Idx v, t1Idx v} := by
        dsimp only [Φ_BS]
        rw [dite_eq_right (by dsimp [dIdx]; omega), dite_eq_right (by dsimp [dIdx]; omega)]
        simp only [hmod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [hveq, ite_eq_right hvo]
      have hw : ∀ a, Φ_BS.wireWeight a (dIdx v) = 1 := fun a => by
        dsimp only [Φ_BS]
        rw [dite_eq_right (by dsimp [dIdx]; omega), dite_eq_right (by dsimp [dIdx]; omega)]
        simp only [hmod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have hne : t0Idx v ≠ t1Idx v := fun h => by
        have := congrArg Fin.val h; dsimp [t0Idx, t1Idx] at this; omega
      rw [Φ_BS.gatePoly_add hg, hin, Finset.sum_pair hne, hw, hw, map_one, one_mul, one_mul]
      have ht0 := ht_eval v 0 (by omega)
      have ht1 := ht_eval v 1 (by omega)
      dsimp only at ht0 ht1
      rw [ite_eq_left rfl] at ht0
      rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at ht1
      rw [ht0, ht1]
      have hsum_list : ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p),
            Φ_BS.gatePoly (dIdx p) * localDeriv v p =
          ((parList v).map fun p => Φ_BS.gatePoly (dIdx p) * localDeriv v p).sum := by
        dsimp only [parList]
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rw [hsum_list]
      have hlen := hpar_len v
      cases hL : parList v with
      | nil => simp
      | cons p0 tl =>
        cases tl with
        | nil => simp
        | cons p1 tl2 =>
          cases tl2 with
          | nil => simp
          | cons _ _ => rw [hL] at hlen; simp at hlen
  -- Reverse-mode telescoping identity: for every variable `j`,
  -- `pderiv j (Φ.gatePoly o) = ∑ v with Φ.gate v = .var j, D(v)`.
  -- Note: gates with index `> o` never contribute to `D(v)` for `v ≤ o`, and `D(v) = 0` for `v >
  -- o`.
  have hD_above_zero : ∀ k (v : Fin s), s - k ≤ v.val → o.val < v.val →
      Φ_BS.gatePoly (dIdx v) = 0 := by
    intro k; induction k with
    | zero => intro v hv _; omega
    | succ k ih =>
      intro v hv hgt
      rw [hd_eval v, ite_eq_right (fun h => by subst h; omega)]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hvp : v ∈ Φ.inEdges p := (Finset.mem_filter.mp hp).2
      have hlt : v.val < p.val := Fin.lt_def.mp (Φ.acyclic p v hvp)
      rw [ih p (by omega) (by omega), zero_mul]
  have htele : ∀ (j : Fin n) (k : ℕ), k ≤ s →
      ∑ v ∈ Finset.univ.filter (fun v : Fin s => v.val < k),
        (if v = o then 1
         else ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p ∧ k ≤ p.val),
           Φ_BS.gatePoly (dIdx p) * localDeriv v p) *
        MvPolynomial.pderiv j (Φ.gatePoly v) +
      ∑ v ∈ Finset.univ.filter (fun v : Fin s => k ≤ v.val ∧ Φ.gate v = .var j),
        Φ_BS.gatePoly (dIdx v) =
      MvPolynomial.pderiv j (Φ.gatePoly o) := by
    intro j k hk
    -- Downward induction on `d = s - k`.
    have hdown : ∀ d : ℕ, d ≤ s →
        let m := s - d
        ∑ v ∈ Finset.univ.filter (fun v : Fin s => v.val < m),
          (if v = o then 1
           else ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p ∧ m ≤ p.val),
             Φ_BS.gatePoly (dIdx p) * localDeriv v p) *
          MvPolynomial.pderiv j (Φ.gatePoly v) +
        ∑ v ∈ Finset.univ.filter (fun v : Fin s => m ≤ v.val ∧ Φ.gate v = .var j),
          Φ_BS.gatePoly (dIdx v) =
        MvPolynomial.pderiv j (Φ.gatePoly o) := by
      intro d
      induction d with
      | zero =>
        intro _
        dsimp only [Nat.sub_zero]
        have h1 : (Finset.univ.filter fun v : Fin s => v.val < s) = Finset.univ := by
          ext v; simp
        have h2 : (Finset.univ.filter fun v : Fin s => s ≤ v.val ∧ Φ.gate v = .var j) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
        rw [h1, h2, Finset.sum_empty, add_zero]
        rw [Finset.sum_eq_single o]
        · simp
        · intro v _ hvo
          have hemp : (Finset.univ.filter fun p : Fin s => v ∈ Φ.inEdges p ∧ s ≤ p.val) = ∅ := by
            ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
          simp [hvo, hemp]
        · intro ho; exact absurd (Finset.mem_univ o) ho
      | succ d ih =>
        intro hd
        have ihm := ih (by omega)
        dsimp only at ihm ⊢
        let m := s - (d + 1)
        have hm_lt : m < s := by omega
        have hms : s - d = m + 1 := by omega
        rw [hms] at ihm
        let w : Fin s := ⟨m, hm_lt⟩
        -- Peel `w` from the first sum of `ihm` and push `w` into the second sum / children of `w`.
        have hflt_split : (Finset.univ.filter fun v : Fin s => v.val < m + 1) =
            insert w (Finset.univ.filter fun v : Fin s => v.val < m) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
            Fin.ext_iff, w]; omega
        have hw_not : w ∉ Finset.univ.filter (fun v : Fin s => v.val < m) := by
          simp [w]
        rw [hflt_split, Finset.sum_insert hw_not] at ihm
        -- Coefficient of `w` in `ihm` equals `Φ_BS.gatePoly (dIdx w)`.
        have hw_coeff :
            (if w = o then 1
             else ∑ p ∈ Finset.univ.filter (fun p : Fin s => w ∈ Φ.inEdges p ∧ m + 1 ≤ p.val),
               Φ_BS.gatePoly (dIdx p) * localDeriv w p) = Φ_BS.gatePoly (dIdx w) := by
          rw [hd_eval w]
          by_cases hwo : w = o
          · simp [hwo]
          · simp only [ite_eq_right hwo]
            congr 1
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, by
              have hlt := Fin.lt_def.mp (Φ.acyclic p w h); dsimp [w] at hlt; omega⟩⟩
        rw [hw_coeff] at ihm
        -- Compare the `m ≤ p.val` sums vs `m + 1 ≤ p.val` sums for `v.val < m`.
        have hstep_v : ∀ v ∈ Finset.univ.filter (fun v : Fin s => v.val < m),
            (if v = o then 1
             else ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p ∧ m ≤ p.val),
               Φ_BS.gatePoly (dIdx p) * localDeriv v p) =
            (if v = o then 1
             else ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p ∧ m + 1 ≤ p.val),
               Φ_BS.gatePoly (dIdx p) * localDeriv v p) +
            (if v ∈ Φ.inEdges w then Φ_BS.gatePoly (dIdx w) * localDeriv v w else 0) := by
          intro v hv
          have hv_lt : v.val < m := (Finset.mem_filter.mp hv).2
          by_cases hvo : v = o
          · subst hvo
            have hDw0 : Φ_BS.gatePoly (dIdx w) = 0 :=
              hD_above_zero s w (by omega) (by dsimp [w]; omega)
            simp [hDw0]
          · simp only [ite_eq_right hvo]
            by_cases hvw : v ∈ Φ.inEdges w
            · rw [ite_eq_left hvw]
              have hset : (Finset.univ.filter fun p : Fin s => v ∈ Φ.inEdges p ∧ m ≤ p.val) =
                  insert w (Finset.univ.filter fun p : Fin s => v ∈ Φ.inEdges p ∧
                    m + 1 ≤ p.val) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
                  Fin.ext_iff, w]
                constructor
                · rintro ⟨h1, h2⟩
                  by_cases hpm : p.val = m
                  · exact Or.inl hpm
                  · exact Or.inr ⟨h1, by omega⟩
                · rintro (hp | ⟨h1, h2⟩)
                  · exact ⟨(Fin.ext hp : p = w) ▸ hvw, by omega⟩
                  · exact ⟨h1, by omega⟩
              rw [hset, Finset.sum_insert (by simp [w]), add_comm]
            · rw [ite_eq_right hvw, add_zero]
              congr 1
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨h1, ?_⟩
                by_contra hlt
                have hpeq : p = w := Fin.ext (by dsimp [w]; omega)
                exact hvw (hpeq ▸ h1)
              · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        have hsum1 : ∑ v ∈ Finset.univ.filter (fun v : Fin s => v.val < m),
            (if v = o then 1
             else ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p ∧ m ≤ p.val),
               Φ_BS.gatePoly (dIdx p) * localDeriv v p) *
            MvPolynomial.pderiv j (Φ.gatePoly v) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin s => v.val < m),
            (if v = o then 1
             else ∑ p ∈ Finset.univ.filter (fun p : Fin s => v ∈ Φ.inEdges p ∧ m + 1 ≤ p.val),
               Φ_BS.gatePoly (dIdx p) * localDeriv v p) *
            MvPolynomial.pderiv j (Φ.gatePoly v) +
          ∑ v ∈ Φ.inEdges w,
            (Φ_BS.gatePoly (dIdx w) * localDeriv v w) * MvPolynomial.pderiv j (Φ.gatePoly v) := by
          have hsub : Φ.inEdges w ⊆ Finset.univ.filter (fun v : Fin s => v.val < m) := by
            intro v hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := Fin.lt_def.mp (Φ.acyclic w v hv); dsimp [w] at this; omega⟩
          rw [Finset.sum_congr rfl fun v hv => by rw [hstep_v v hv, add_mul],
            Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun v hv => by rw [ite_eq_left hv]
          · intro v _ hnot; rw [ite_eq_right hnot, zero_mul]
        -- Also split the second sum at `w`.
        have hsum2 : ∑ v ∈ Finset.univ.filter (fun v : Fin s => m ≤ v.val ∧ Φ.gate v = .var j),
            Φ_BS.gatePoly (dIdx v) =
          (if Φ.gate w = .var j then Φ_BS.gatePoly (dIdx w) else 0) +
          ∑ v ∈ Finset.univ.filter (fun v : Fin s => m + 1 ≤ v.val ∧ Φ.gate v = .var j),
            Φ_BS.gatePoly (dIdx v) := by
          by_cases hgw : Φ.gate w = .var j
          · rw [ite_eq_left hgw]
            have hset : (Finset.univ.filter fun v : Fin s => m ≤ v.val ∧ Φ.gate v = .var j) =
                insert w (Finset.univ.filter fun v : Fin s => m + 1 ≤ v.val ∧
                  Φ.gate v = .var j) := by
              ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
                Fin.ext_iff, w]
              constructor
              · rintro ⟨h1, h2⟩
                by_cases hvm : v.val = m
                · exact Or.inl hvm
                · exact Or.inr ⟨by omega, h2⟩
              · rintro (hv | ⟨h1, h2⟩)
                · exact ⟨by omega, (Fin.ext hv : v = w) ▸ hgw⟩
                · exact ⟨by omega, h2⟩
            rw [hset, Finset.sum_insert (by simp [w])]
          · rw [ite_eq_right hgw, zero_add]
            congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              by_contra hlt
              have hveq : v = w := Fin.ext (by dsimp [w]; omega)
              exact hgw (hveq ▸ h2)
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        -- Finally show `D(w) * pderiv j (Φ.gatePoly w)` equals the sum over `Φ.inEdges w` plus
        -- the variable term at `w`.
        have hw_push : Φ_BS.gatePoly (dIdx w) * MvPolynomial.pderiv j (Φ.gatePoly w) =
            ∑ v ∈ Φ.inEdges w,
              (Φ_BS.gatePoly (dIdx w) * localDeriv v w) * MvPolynomial.pderiv j (Φ.gatePoly v) +
            (if Φ.gate w = .var j then Φ_BS.gatePoly (dIdx w) else 0) := by
          cases hgw : Φ.gate w with
          | const c =>
            have hemp := Φ.input_inEdges_empty w (Or.inr ⟨c, hgw⟩)
            rw [Φ.gatePoly_const hgw, pderiv_C, mul_zero, hemp, Finset.sum_empty]
            simp
          | var x =>
            have hemp := Φ.input_inEdges_empty w (Or.inl ⟨x, hgw⟩)
            rw [Φ.gatePoly_var hgw, pderiv_X, hemp, Finset.sum_empty, zero_add]
            by_cases hxj : x = j
            · subst hxj; simp
            · simp [hxj]
          | add =>
            rw [hchain_gate j w (Or.inl hgw), Finset.mul_sum]
            simp [mul_assoc]
          | mul =>
            rw [hchain_gate j w (Or.inr hgw), Finset.mul_sum]
            simp [mul_assoc]
        rw [hsum1, hsum2, ← ihm, hw_push]
        ring
    have hres := hdown (s - k) (by omega)
    have hsub : s - (s - k) = k := by omega
    simpa [hsub] using hres
  -- Read off the `n` output gates of `Φ_BS`.
  refine ⟨Φ_BS, rfl, hBS_fi, hBS_ro, (Φ_BS.computesTuple_iff _).mpr ?_⟩
  let outBS (j : Fin n) : Fin Φ_BS.size :=
    if h : ∃ v : Fin s, Φ.gate v = .var j then dIdx h.choose else zeroIdx
  refine ⟨outBS, fun j => ?_⟩
  have h0 := htele j 0 (Nat.zero_le s)
  have hemp0 : (Finset.univ.filter fun v : Fin s => v.val < 0) = ∅ := by
    ext v; simp
  rw [hemp0, Finset.sum_empty, zero_add] at h0
  dsimp only [outBS]
  split_ifs with hex
  · let v0 := hex.choose
    have hv0 : Φ.gate v0 = .var j := hex.choose_spec
    have hset : (Finset.univ.filter fun v : Fin s => 0 ≤ v.val ∧ Φ.gate v = .var j) = {v0} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, true_and,
        Finset.mem_singleton]
      exact ⟨fun h => (Φ.isReadOnce_iff.mp hro) j v v0 h hv0, fun h => h ▸ hv0⟩
    rw [hset, Finset.sum_singleton] at h0
    exact h0
  · have hemp : (Finset.univ.filter fun v : Fin s => 0 ≤ v.val ∧ Φ.gate v = .var j) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, true_and,
        Finset.notMem_empty, iff_false]
      intro h; exact hex ⟨v, h⟩
    rw [hemp, Finset.sum_empty] at h0
    exact hzero.trans h0

/-- Unconditional `O(C_p^r(f)²)` multi-output read-once planar circuit upper bound for computing
all first-order partial derivatives `(∂_{x_1} f, ..., ∂_{x_n} f)` of any polynomial `f`
(`multi-op.tex:159-164` via `fan_in_out_two_of_isFanInTwo`, `baurStrassen_of_fanInOutTwo`, and
`planarization_circuit`). -/
theorem baurStrassen_readOnce_planar_quadratic {n : ℕ} (f : MvPolynomial (Fin n) F)
    (hf : ∃ Φ : ArithCircuit F (Fin n),
      Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.Computes f) :
    let s := readOncePlanarCircuitSize f
    multiReadOncePlanarCircuitSize (fun j : Fin n => MvPolynomial.pderiv j f) ≤
      (2 * (12 * s + 1) + 1) * (4 * (12 * s + 1) + 1) := by
  classical
  intro s
  let S : Set ℕ := {k : ℕ | ∃ Φ : ArithCircuit F (Fin n),
    Φ.size = k ∧ Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.Computes f}
  have hne : S.Nonempty := by
    obtain ⟨Φ, hfi, hroP, hcomp⟩ := hf
    exact ⟨Φ.size, Φ, rfl, hfi, hroP, hcomp⟩
  obtain ⟨Φ, hsz, hfi, hroP, hcomp⟩ := Nat.sInf_mem hne
  have hEq : s = Φ.size := hsz.symm
  obtain ⟨hP, hro⟩ := (Φ.isReadOncePlanar_iff).mp hroP
  obtain ⟨o, ho⟩ := (Φ.computes_iff f).mp hcomp
  obtain ⟨Φ₁, emb₁, hsz₁, hfio₁, _, hro₁, hpoly₁⟩ := fan_in_out_two_of_isFanInTwo Φ hfi hP
  obtain ⟨Φ_BS, hsz_BS, hfi_BS, hro_BS, hcomp_BS⟩ :=
    baurStrassen_of_fanInOutTwo Φ₁ hfio₁ (hro₁ hro) (emb₁ o)
  obtain ⟨Φ_P, emb_P, hsz_P, hfi_P, hP_P, hro_P, hpoly_P⟩ := planarization_circuit Φ_BS hfi_BS
  obtain ⟨out_BS, hout_BS⟩ := (Φ_BS.computesTuple_iff _).mp hcomp_BS
  have hcomp_P : Φ_P.ComputesTuple (fun j : Fin n => MvPolynomial.pderiv j f) :=
    (Φ_P.computesTuple_iff _).mpr ⟨fun j => emb_P (out_BS j), fun j => by
      rw [hpoly_P (out_BS j), hout_BS j, hpoly₁ o, ho]⟩
  have hmem : Φ_P.size ∈ {k : ℕ | ∃ Ψ : ArithCircuit F (Fin n),
      Ψ.size = k ∧ Ψ.IsFanInTwo ∧ Ψ.IsReadOncePlanar ∧
        Ψ.ComputesTuple (fun j : Fin n => MvPolynomial.pderiv j f)} :=
    ⟨Φ_P, rfl, hfi_P, (Φ_P.isReadOncePlanar_iff).mpr ⟨hP_P, hro_P hro_BS⟩, hcomp_P⟩
  have hsz_le : Φ_P.size ≤ (2 * (12 * s + 1) + 1) * (4 * (12 * s + 1) + 1) := by
    have h1 : Φ_BS.size ≤ 12 * s + 1 := by omega
    rw [hsz_P]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (Nat.sInf_le hmem).trans hsz_le

/-! ### 3. Compiling Obstructions to the `multi-op.tex:163-164` Crossover Mechanism -/

/-- **Triangle-free Euler edge bound**: every connected triangle-free planar simple graph on
`n ≥ 3` vertices with minimum degree `≥ 2` has at most `2 * n - 4` edges. -/
theorem card_edgeFinset_le_two_mul_sub_four_of_triangleFree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsPlanarGraph G) (hconn : G.Connected)
    (htf : ∀ u v w : Fin n, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (hmindeg : ∀ v : Fin n, 2 ≤ G.degree v) (hn : 3 ≤ n) :
    G.edgeFinset.card ≤ 2 * n - 4 := by
  classical
  obtain ⟨r, hr⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp hG
  let LG := toListedGraph G
  have hLG := toListedGraph_endpoints_declared G
  have hdeg_dart : ∀ v : Fin n,
      2 ≤ (Finset.univ.filter fun d : Dart LG => d.vertex = v.val).card := by
    intro v
    have hcard : 2 ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmindeg v
    have hex_d : ∀ w ∈ G.neighborFinset v, ∃ d : Dart LG,
        d.vertex = v.val ∧ d.reverse.vertex = w.val := by
      intro w hw
      have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      have hne : v.val ≠ w.val := Fin.val_ne_of_ne (G.ne_of_adj hvw)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
          ((mem_toListedGraph_edges G (v.val, w.val)).mpr ⟨v.isLt, w.isLt, hlt, hvw⟩)
        exact ⟨(⟨k, hk⟩, false), by rw [dart_vertex_false]; exact congrArg Prod.fst hget,
          by change Dart.vertex (G := LG) (⟨k, hk⟩, true) = w.val
             rw [dart_vertex_true]; exact congrArg Prod.snd hget⟩
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
          ((mem_toListedGraph_edges G (w.val, v.val)).mpr ⟨w.isLt, v.isLt, hgt, hvw.symm⟩)
        exact ⟨(⟨k, hk⟩, true), by rw [dart_vertex_true]; exact congrArg Prod.snd hget,
          by change Dart.vertex (G := LG) (⟨k, hk⟩, false) = w.val
             rw [dart_vertex_false]; exact congrArg Prod.fst hget⟩
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    obtain ⟨d0, _, _⟩ := hex_d w0 hw0
    choose dfn hdf1 hdf2 using hex_d
    have hle : (G.neighborFinset v).card ≤
        (Finset.univ.filter fun d : Dart LG => d.vertex = v.val).card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if hw : w ∈ G.neighborFinset v then dfn w hw else d0) ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe] at hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hw]
        exact hdf1 w hw
      · intro w1 hw1 w2 hw2 heq
        simp only [Finset.mem_coe] at hw1 hw2
        simp only [dite_eq_left hw1, dite_eq_left hw2] at heq
        have := congrArg (fun d : Dart LG => d.reverse.vertex) heq
        rw [hdf2 w1 hw1, hdf2 w2 hw2] at this
        exact Fin.ext this
    omega
  have hdart_adj : ∀ d : Dart LG,
      ∃ hu : d.vertex < n, ∃ hv : d.reverse.vertex < n,
        G.Adj ⟨d.vertex, hu⟩ ⟨d.reverse.vertex, hv⟩ := by
    rintro ⟨i, b⟩
    have hm := (mem_toListedGraph_edges G LG.edges[i]).mp (List.getElem_mem i.isLt)
    cases b
    · rw [dart_vertex_false, show Dart.reverse (i, false) = (i, true) from rfl, dart_vertex_true]
      exact ⟨hm.1, hm.2.1, hm.2.2.2⟩
    · rw [dart_vertex_true, show Dart.reverse (i, true) = (i, false) from rfl, dart_vertex_false]
      exact ⟨hm.2.1, hm.1, hm.2.2.2.symm⟩
  have hface_ge4 : ∀ d : Dart LG,
      4 ≤ (Finset.univ.filter fun e : Dart LG => r.faceNext.SameCycle d e).card := by
    intro d
    have hne_loop : ∀ a : Dart LG, a.vertex ≠ a.reverse.vertex := fun a => by
      obtain ⟨hu, hv, hadj⟩ := hdart_adj a
      exact fun h => G.ne_of_adj hadj (Fin.ext h)
    have hnot_fix_rot : ∀ a : Dart LG, r.rotate.symm a ≠ a := by
      intro a hfix
      obtain ⟨hu, _, _⟩ := hdart_adj a
      have h2 := hdeg_dart ⟨a.vertex, hu⟩
      have hsub : (Finset.univ.filter fun e : Dart LG => e.vertex = a.vertex) ⊆ {a} := by
        intro e he
        rw [Finset.mem_singleton]
        have hsc : r.rotate.SameCycle e a := (r.sameCycle_iff e a).mpr (Finset.mem_filter.mp he).2
        have hrot_fix : r.rotate a = a := by simpa using (congrArg r.rotate hfix).symm
        exact hsc.eq_of_right hrot_fix
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      dsimp only at h2; omega
    have hnext_v : ∀ a : Dart LG, (r.faceNext a).vertex = a.reverse.vertex := fun a => by
      change (r.rotate.symm a.reverse).vertex = a.reverse.vertex
      rw [← r.vertex_rotate (r.rotate.symm a.reverse), r.rotate.apply_symm_apply]
    have hne_step : ∀ a : Dart LG, a ≠ r.faceNext a := fun a h =>
      hne_loop a ((congrArg Dart.vertex h).trans (hnext_v a))
    have hne_step2 : ∀ a : Dart LG, a ≠ r.faceNext (r.faceNext a) := by
      intro a h
      let a1 := r.faceNext a
      have hrev_eq : a1.reverse.vertex = a.vertex := by
        rw [← hnext_v a1]; exact (congrArg Dart.vertex h).symm
      by_cases hsame : a1.1 = a.1
      · by_cases hbc : a1.2 = a.2
        · exact hne_step a (Prod.ext hsame.symm hbc.symm)
        · have ha1_eq : a1 = a.reverse := by
            rcases a with ⟨i, b⟩; rcases ha1' : a1 with ⟨j, c⟩
            rw [ha1'] at hsame hbc; dsimp only at hsame hbc; subst hsame
            cases b <;> cases c <;> first | exact absurd rfl hbc | rfl
          exact hnot_fix_rot a.reverse ha1_eq
      · have hpair_dart : ∀ x : Dart LG,
            (x.vertex = LG.edges[x.1].1 ∧ x.reverse.vertex = LG.edges[x.1].2) ∨
            (x.vertex = LG.edges[x.1].2 ∧ x.reverse.vertex = LG.edges[x.1].1) := by
          rintro ⟨idx, b⟩; cases b
          · exact Or.inl ⟨dart_vertex_false idx, dart_vertex_true idx⟩
          · exact Or.inr ⟨dart_vertex_true idx, dart_vertex_false idx⟩
        have hlt_a :=
          ((mem_toListedGraph_edges G LG.edges[a.1]).mp (List.getElem_mem a.1.isLt)).2.2.1
        have hlt_a1 :=
          ((mem_toListedGraph_edges G LG.edges[a1.1]).mp (List.getElem_mem a1.1.isLt)).2.2.1
        have hva1 : a1.vertex = a.reverse.vertex := hnext_v a
        have hedge_eq : LG.edges[a1.1] = LG.edges[a.1] := by
          rcases hpair_dart a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hpair_dart a1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
            exact Prod.ext (by omega) (by omega)
        exact hsame (List.nodup_iff_injective_getElem.mp (toListedGraph_edges_nodup G) hedge_eq)
    let d1 := r.faceNext d
    let d2 := r.faceNext d1
    let d3 := r.faceNext d2
    have hd_ne_d3 : d ≠ d3 := by
      intro h
      obtain ⟨hv0, hv1, hadj01⟩ := hdart_adj d
      obtain ⟨hv1', hv2, hadj12⟩ := hdart_adj d1
      obtain ⟨hv2', hv3, hadj23⟩ := hdart_adj d2
      have he1 : (⟨d.reverse.vertex, hv1⟩ : Fin n) = ⟨d1.vertex, hv1'⟩ :=
        Fin.ext (hnext_v d).symm
      have he2 : (⟨d1.reverse.vertex, hv2⟩ : Fin n) = ⟨d2.vertex, hv2'⟩ :=
        Fin.ext (hnext_v d1).symm
      have he3 : (⟨d2.reverse.vertex, hv3⟩ : Fin n) = ⟨d.vertex, hv0⟩ :=
        Fin.ext ((hnext_v d2).symm.trans (congrArg Dart.vertex h.symm))
      rw [he1] at hadj01; rw [he2] at hadj12; rw [he3] at hadj23
      exact htf _ _ _ hadj01 hadj12 hadj23.symm
    have hsub : ({d, d1, d2, d3} : Finset (Dart LG)) ⊆
        Finset.univ.filter fun e : Dart LG => r.faceNext.SameCycle d e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact .rfl
      · exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
      · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
      · exact Equiv.Perm.sameCycle_apply_right.mpr
          (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
    have h01 : d ≠ d1 := hne_step d
    have h02 : d ≠ d2 := hne_step2 d
    have h12 : d1 ≠ d2 := hne_step d1
    have h13 : d1 ≠ d3 := hne_step2 d1
    have h23 : d2 ≠ d3 := hne_step d2
    have h4 : ({d, d1, d2, d3} : Finset (Dart LG)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, hd_ne_d3]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]
    exact h4 ▸ Finset.card_le_card hsub
  -- Pick root `0 : Fin n`; by connectedness, all vertices and edges lie in its component.
  let root : Fin n := ⟨0, by omega⟩
  have hall_sc : ∀ v : Fin n, RotationCertificate.SameComponent LG root.val v.val := fun v =>
    (sameComponent_toListedGraph_iff G root v).mpr (hconn root v)
  have hcompV : (LG.componentVertexSet root.val).card = n := by
    have hset : LG.componentVertexSet root.val = Finset.range n := by
      ext u
      dsimp only [LG]
      simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset,
        mem_toListedGraph_vertices, Finset.mem_range]
      exact ⟨fun h => h.1, fun hu => ⟨hu, hall_sc ⟨u, hu⟩⟩⟩
    rw [hset, Finset.card_range]
  have hcompE : (LG.componentEdgeSet root.val).card = LG.edges.length := by
    have hset : LG.componentEdgeSet root.val = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      rw [LG.mem_componentEdgeSet_iff root.val hLG i false]
      have hvlt : (Dart.vertex (G := LG) (i, false)) < n :=
        (mem_toListedGraph_vertices G _).mp (vertex_mem hLG (i, false))
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (vertex_mem hLG (i, false)), hall_sc ⟨_, hvlt⟩⟩
    rw [hset, Finset.card_univ, Fintype.card_fin]
  -- Pick a dart at `root` (exists since `degree root ≥ 2`).
  have hroot_d : ∃ d : Dart LG, d.vertex = root.val := by
    have hpos : 0 < (Finset.univ.filter fun d : Dart LG => d.vertex = root.val).card := by
      have := hdeg_dart root; omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    exact ⟨d, (Finset.mem_filter.mp hd).2⟩
  obtain ⟨d0, hd0⟩ := hroot_d
  have heuler := (r.numericalGenusZero_iff_component_cards hLG).mp hr d0
  rw [hd0] at heuler
  change (LG.componentVertexSet root.val).card + (r.componentFaceIndices root.val).card =
    (LG.componentEdgeSet root.val).card + 2 at heuler
  -- `4 * F ≤ 2 * E`.
  let orb (i : Fin (2 * LG.edges.length)) : Finset (Dart LG) :=
    Finset.univ.filter fun e => r.faceNext.SameCycle ((Dart.indexEquiv LG).symm i) e
  have hdisj :
      (r.componentFaceIndices root.val : Set (Fin (2 * LG.edges.length))).PairwiseDisjoint orb := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    have hsame : r.faceNext.SameCycle ((Dart.indexEquiv LG).symm i) ((Dart.indexEquiv LG).symm j) :=
      (Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm
    have heq := (r.existsUnique_faceRepresentative ((Dart.indexEquiv LG).symm i)).unique
      ⟨.rfl, (Finset.mem_filter.mp hi).2.2⟩ ⟨hsame, (Finset.mem_filter.mp hj).2.2⟩
    exact hij ((Dart.indexEquiv LG).symm.injective heq)
  have h4F : 4 * (r.componentFaceIndices root.val).card ≤ 2 * LG.edges.length := by
    calc 4 * (r.componentFaceIndices root.val).card
        = ∑ _i ∈ r.componentFaceIndices root.val, 4 := by simp [mul_comm]
      _ ≤ ∑ i ∈ r.componentFaceIndices root.val, (orb i).card :=
          Finset.sum_le_sum fun i _ => hface_ge4 _
      _ = ((r.componentFaceIndices root.val).biUnion orb).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Dart LG)).card := Finset.card_le_univ _
      _ = 2 * LG.edges.length := by
          rw [Finset.card_univ, Fintype.card_congr (Dart.indexEquiv LG), Fintype.card_fin]
  have hE_eq : LG.edges.length = G.edgeFinset.card := toListedGraph_edges_length G
  rw [hcompV, hcompE] at heuler
  omega

/-- Complete bipartite graph `K_{3,3}` on `Fin 6` (`{0, 1, 2}` vs `{3, 4, 5}`). -/
@[expose]
def k33Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidable adjacency relation for `k33Graph`. -/
local instance instDecidableRelK33 : DecidableRel k33Graph.Adj := fun u v => by
  unfold k33Graph; infer_instance

/-- **`K_{3,3}` non-planarity**: `K_{3,3}` is not planar (`9 > 2 * 6 - 4 = 8`), obstructing any
vertex-disjoint 2-lane `(forward, backward)` local routing inside the disk of a 3-valent gate. -/
theorem k33_not_planar : ¬ IsPlanarGraph k33Graph := by
  intro hP
  have hconn : k33Graph.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
    · exact (SimpleGraph.Adj.reachable (show k33Graph.Adj u 3 from Or.inl ⟨hu, le_rfl⟩)).trans
        (SimpleGraph.Adj.reachable (show k33Graph.Adj 3 v from Or.inr ⟨le_rfl, hv⟩))
    · exact SimpleGraph.Adj.reachable (show k33Graph.Adj u v from Or.inl ⟨hu, by omega⟩)
    · exact SimpleGraph.Adj.reachable (show k33Graph.Adj u v from Or.inr ⟨by omega, hv⟩)
    · exact (SimpleGraph.Adj.reachable (show k33Graph.Adj u 0 from Or.inr ⟨by omega,
        by omega⟩)).trans
        (SimpleGraph.Adj.reachable (show k33Graph.Adj 0 v from Or.inl ⟨by omega, by omega⟩))
  have htf : ∀ u v w : Fin 6, k33Graph.Adj u v → k33Graph.Adj v w → ¬ k33Graph.Adj u w := by
    decide
  have hdeg : ∀ v : Fin 6, 2 ≤ k33Graph.degree v := by decide
  have hbound := card_edgeFinset_le_two_mul_sub_four_of_triangleFree k33Graph hP hconn htf hdeg
    (by omega)
  have hedge : k33Graph.edgeFinset.card = 9 := by decide
  omega

/-- The `3 × 3` grid prism graph `P_3 □ P_3 □ K_2` on `Fin 18` (vertices encoded as
`9 * layer + 3 * row + col` with `layer ∈ {0, 1}`, `row, col ∈ {0, 1, 2}`), modeling the naive
two-layer union `Φ ∪ Φ^rev` of a `3 × 3` planar grid circuit. -/
@[expose]
def gridPrism33 : SimpleGraph (Fin 18) where
  Adj u v :=
    let lu := u.val / 9; let ru := (u.val % 9) / 3; let cu := u.val % 3
    let lv := v.val / 9; let rv := (v.val % 9) / 3; let cv := v.val % 3
    (ru = rv ∧ cu = cv ∧ lu ≠ lv) ∨
    (lu = lv ∧ ru = rv ∧ (cu + 1 = cv ∨ cv + 1 = cu)) ∨
    (lu = lv ∧ cu = cv ∧ (ru + 1 = rv ∨ rv + 1 = ru))
  symm := ⟨fun u v h => by
    dsimp only at h ⊢
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)⟩
  loopless := ⟨fun u h => by dsimp only at h; omega⟩

/-- Decidable adjacency relation for `gridPrism33`. -/
local instance instDecidableRelGridPrism33 : DecidableRel gridPrism33.Adj := fun u v => by
  unfold gridPrism33; infer_instance

/-- **Non-planarity of `Φ ∪ Φ^rev` (`multi-op.tex:163-164`)**: the `3 × 3` grid prism
`P_3 □ P_3 □ K_2` (`18` vertices, `33` edges, bipartite/triangle-free) is not planar
(`33 > 2 * 18 - 4 = 32`). -/
theorem grid_prism_not_planar : ¬ IsPlanarGraph gridPrism33 := by
  intro hP
  have htf : ∀ u v w : Fin 18,
      gridPrism33.Adj u v → gridPrism33.Adj v w → ¬ gridPrism33.Adj u w := by
    have hpar : ∀ a b : Fin 18, gridPrism33.Adj a b →
        (a.val / 9 + (a.val % 9) / 3 + a.val % 3) % 2 ≠
        (b.val / 9 + (b.val % 9) / 3 + b.val % 3) % 2 := by decide
    intro u v w h1 h2 h3
    have p1 := hpar u v h1
    have p2 := hpar v w h2
    have p3 := hpar u w h3
    omega
  have hdeg : ∀ v : Fin 18, 2 ≤ gridPrism33.degree v := by decide
  have hconn : gridPrism33.Connected := by
    have hstep_dec : ∀ x : Fin 18, x ≠ 0 →
        ∃ y : Fin 18, y.val < x.val ∧ gridPrism33.Adj x y := by decide
    have hreach0 : ∀ k (x : Fin 18), x.val < k → gridPrism33.Reachable x 0 := by
      intro k; induction k with
      | zero => intro x hx; omega
      | succ k ih =>
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0]
        · obtain ⟨y, hy_lt, hadj⟩ := hstep_dec x hx0
          exact (SimpleGraph.Adj.reachable hadj).trans (ih y (by omega))
    exact SimpleGraph.Connected.mk fun u v =>
      (hreach0 18 u u.isLt).trans (hreach0 18 v v.isLt).symm
  have hbound := card_edgeFinset_le_two_mul_sub_four_of_triangleFree gridPrism33 hP hconn htf hdeg
    (by omega)
  have hedge : gridPrism33.edgeFinset.card = 33 := by decide
  omega

/-- **Directed-cycle obstruction for forward-backward crossovers (`multi-op.tex:163-164`)**:
in any directed graph `adj` on `V`, if a forward gate `v₁` has a directed path to a backward gate
`u₂` (`v₁ →* u₂`), and a planar crossover gadget replacing crossing wires `(u₁ → v₁)` and
`(u₂ → v₂)` forces both directed paths through a common vertex `w` (`w →* v₁` and `u₂ →* w`, with
at least one nonempty directed step along `w →* v₁ →* u₂ →* w`), then `w` lies on a directed cycle
(`Relation.TransGen adj w w`), contradicting acyclicity of any arithmetic circuit. -/
theorem crossover_forward_backward_cycle_obstruction {V : Type*} (adj : V → V → Prop)
    {v₁ u₂ w : V}
    (hfb : Relation.ReflTransGen adj v₁ u₂)
    (hw_out : Relation.ReflTransGen adj w v₁)
    (hin_w : Relation.ReflTransGen adj u₂ w)
    (hstrict : Relation.TransGen adj v₁ u₂ ∨ Relation.TransGen adj w v₁ ∨
      Relation.TransGen adj u₂ w) :
    Relation.TransGen adj w w := by
  have h_rt_t : ∀ {a b c : V}, Relation.ReflTransGen adj a b → Relation.TransGen adj b c →
      Relation.TransGen adj a c := by
    intro a b c hab hbc
    cases Relation.reflTransGen_iff_eq_or_transGen.mp hab with
    | inl heq => subst heq; exact hbc
    | inr ht => exact ht.trans hbc
  have h_t_rt : ∀ {a b c : V}, Relation.TransGen adj a b → Relation.ReflTransGen adj b c →
      Relation.TransGen adj a c := by
    intro a b c hab hbc
    cases Relation.reflTransGen_iff_eq_or_transGen.mp hbc with
    | inl heq => subst heq; exact hab
    | inr ht => exact hab.trans ht
  rcases hstrict with h1 | h2 | h3
  · exact h_t_rt (h_rt_t hw_out h1) hin_w
  · exact h_t_rt h2 (hfb.trans hin_w)
  · exact h_rt_t (hw_out.trans hfb) h3

omit [Field F] in
/-- Specialization of `crossover_forward_backward_cycle_obstruction` to `ArithCircuit`: no
arithmetic circuit (which is strictly topologically ordered by `acyclic`) can simultaneously
contain `v₁ →* u₂`, `w →* v₁`, and `u₂ →* w` with at least one wire step. -/
theorem arithCircuit_no_forward_backward_crossover {ι : Type*} (Φ : ArithCircuit F ι)
    {v₁ u₂ w : Fin Φ.size}
    (hfb : Relation.ReflTransGen Φ.circuitDigraph.Adj v₁ u₂)
    (hw_out : Relation.ReflTransGen Φ.circuitDigraph.Adj w v₁)
    (hin_w : Relation.ReflTransGen Φ.circuitDigraph.Adj u₂ w)
    (hstrict : Relation.TransGen Φ.circuitDigraph.Adj v₁ u₂ ∨
      Relation.TransGen Φ.circuitDigraph.Adj w v₁ ∨
      Relation.TransGen Φ.circuitDigraph.Adj u₂ w) :
    False := by
  have hcyc := crossover_forward_backward_cycle_obstruction Φ.circuitDigraph.Adj
    hfb hw_out hin_w hstrict
  have hlt : ∀ a b : Fin Φ.size, Relation.TransGen Φ.circuitDigraph.Adj a b → a < b := by
    intro a b hab
    induction hab with
    | single h => exact Φ.acyclic _ _ h
    | tail _ h ih => exact lt_trans ih (Φ.acyclic _ _ h)
  exact lt_irrefl w (hlt w w hcyc)


end PlanarBaurStrassen

end Papers.arxiv_2509_11322
