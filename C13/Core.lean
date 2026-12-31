import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-! Substitution tables over a pool of blocks, with free places.

A block is a class of 169 six-letter words over the 13-cycle, written as one number below 13^4 = 28561. A partial word is a list of places,
each holding a block or nothing (`none`, a free place). It weighs `z` to the number of its blocks. A node of the
certificate stands for lists of partial words (its cells, numbered below 59) and cell 59, the word with nothing fixed.
`Good` says that the lists exist, weigh at least what the node states, use pool blocks only, and are apart wherever the
node's bit mask says so. One table step keeps `Good`. -/

namespace C13

/-- Equal or neighbours modulo 13. -/
def near (x y : ℕ) : Bool := (x + 1) % 13 == y % 13 || x % 13 == y % 13 || (y + 1) % 13 == x % 13

/-- Difference modulo 13. -/
def df (x y : ℕ) : ℕ := (x % 13 + 13 - y % 13) % 13

/-- Differences 0 to 3 up or down. -/
def cA (d : ℕ) : Bool := Nat.ble d 3 || Nat.ble 10 d

/-- The three boxes for the first and the last digit. -/
def cB (p q : ℕ) : Bool :=
  ((Nat.ble p 1 || Nat.beq p 12) && (Nat.ble q 1 || Nat.beq q 12)) ||
  (Nat.ble 10 p && (Nat.ble 11 q || Nat.beq q 0)) ||
  (Nat.ble 1 p && Nat.ble p 3 && Nat.ble q 2)

/-- Confusable blocks: some two of the 169 words they stand for are confusable (`fiber_far` in `Capacity`). -/
def clash (x y : ℕ) : Bool :=
  near (x / 13) (y / 13) && (cA (df (x / 169) (y / 169)) && cB (df (x / 2197) (y / 2197)) (df x y))

theorem near_symm (x y : ℕ) : near x y = near y x := by
  unfold near
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq]
  omega

theorem cA_symm (x y : ℕ) : cA (df x y) = cA (df y x) := by
  unfold cA df
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Nat.ble_eq]
  omega

theorem cB_neg : ∀ p < 13, ∀ q < 13, cB p q = cB ((13 - p) % 13) ((13 - q) % 13) := by decide

theorem df_symm (x y : ℕ) : df y x = (13 - df x y) % 13 := by unfold df; omega

theorem df_lt (x y : ℕ) : df x y < 13 := Nat.mod_lt _ (by norm_num)

theorem clash_symm (x y : ℕ) : clash x y = clash y x := by
  unfold clash
  rw [near_symm (x / 13), cA_symm (x / 169), cB_neg _ (df_lt _ _) _ (df_lt _ _), ← df_symm, ← df_symm]

/-- Two partial words are apart: some place holds a block in both, and the two are not confusable. -/
def PApart : List (Option ℕ) → List (Option ℕ) → Prop
  | x :: u, y :: v => (∃ a b, x = some a ∧ y = some b ∧ clash a b = false) ∨ PApart u v
  | _, _ => False

theorem PApart.symm : ∀ {u v : List (Option ℕ)}, PApart u v → PApart v u
  | x :: u, y :: v, h => by
    rcases h with ⟨a, b, h1, h2, h3⟩ | h
    · exact Or.inl ⟨b, a, h2, h1, by rw [clash_symm]; exact h3⟩
    · exact Or.inr (PApart.symm h)
  | [], _, h => by simp [PApart] at h
  | _ :: _, [], h => by simp [PApart] at h

theorem PApart.left : ∀ {u v : List (Option ℕ)} (a b : List (Option ℕ)), PApart u v → PApart (u ++ a) (v ++ b)
  | x :: u, y :: v, a, b, h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (PApart.left a b h)
  | [], _, _, _, h => by simp [PApart] at h
  | _ :: _, [], _, _, h => by simp [PApart] at h

theorem PApart.right : ∀ {u v : List (Option ℕ)} {a b : List (Option ℕ)}, u.length = v.length → PApart a b →
    PApart (u ++ a) (v ++ b)
  | [], [], _, _, _, h => h
  | x :: u, y :: v, _, _, hl, h => Or.inr (PApart.right (by simpa using hl) h)
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-- Number of blocks fixed in a partial word. -/
def spec : List (Option ℕ) → ℕ
  | [] => 0
  | none :: u => spec u
  | some _ :: u => spec u + 1

theorem spec_append : ∀ u v : List (Option ℕ), spec (u ++ v) = spec u + spec v
  | [], v => by simp [spec]
  | none :: u, v => by simp [spec, spec_append u v]
  | some _ :: u, v => by simp [spec, spec_append u v]; omega

theorem spec_free : ∀ e, spec (List.replicate e none) = 0
  | 0 => rfl
  | e + 1 => by simp [List.replicate_succ, spec, spec_free e]

/-- Weight of a list of partial words. -/
noncomputable def wt (z : ℝ) (L : List (List (Option ℕ))) : ℝ := (L.map fun u => z ^ spec u).sum

theorem wt_nonneg {z : ℝ} (hz : 0 ≤ z) (L : List (List (Option ℕ))) : 0 ≤ wt z L :=
  List.sum_nonneg fun x hx => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact pow_nonneg hz _

theorem wt_flatMap {α : Type} (z : ℝ) (f : α → List (List (Option ℕ))) : ∀ l : List α,
    wt z (l.flatMap f) = (l.map fun x => wt z (f x)).sum
  | [] => by simp [wt]
  | x :: l => by
    have := wt_flatMap z f l
    simp only [wt] at this ⊢
    simp [this]

theorem wt_map_append (z : ℝ) (u : List (Option ℕ)) (L : List (List (Option ℕ))) :
    wt z (L.map (u ++ ·)) = z ^ spec u * wt z L := by
  unfold wt
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun v _ => by simp [spec_append, pow_add]

/-- One word out of each list, joined. -/
def joinAll : List (List (List (Option ℕ))) → List (List (Option ℕ))
  | [] => [[]]
  | L :: Ls => L.flatMap fun x => (joinAll Ls).map (x ++ ·)

theorem mem_joinAll_cons {L : List (List (Option ℕ))} {Ls : List (List (List (Option ℕ)))} {u : List (Option ℕ)} :
    u ∈ joinAll (L :: Ls) ↔ ∃ x ∈ L, ∃ y ∈ joinAll Ls, x ++ y = u := by
  simp [joinAll]

theorem wt_joinAll (z : ℝ) : ∀ Ls : List (List (List (Option ℕ))), wt z (joinAll Ls) = (Ls.map (wt z)).prod
  | [] => by simp [joinAll, wt, spec]
  | L :: Ls => by
    rw [joinAll, wt_flatMap]
    simp only [wt_map_append, List.map_cons, List.prod_cons, ← wt_joinAll z Ls]
    rw [List.sum_map_mul_right]
    rfl

/-- Weights are whole numbers over this one. -/
def SC : ℕ := 10 ^ 40

/-- `e` places per word, the cell weights times `SC`, and the bit mask of the pairs that are apart. -/
structure Nd where
  e : ℕ
  w : List ℕ
  R : ℕ

/-- Bit of the pair `{a, b}`. For `a = b` it says that the cell is apart inside. -/
def bit (R a b : ℕ) : Bool := if Nat.ble a b then R.testBit (60 * a + b) else R.testBit (60 * b + a)

theorem bit_symm (R a b : ℕ) : bit R a b = bit R b a := by
  unfold bit
  simp only [Nat.ble_eq]
  rcases lt_trichotomy a b with h | h | h
  · rw [ite_eq_left h.le, ite_eq_right (by omega)]
  · rw [h]
  · rw [ite_eq_right (by omega), ite_eq_left h.le]

def Fam (P : List ℕ) (z : ℝ) (n : Nd) (F : ℕ → List (List (Option ℕ))) : Prop :=
  (∀ a, (n.w.getD a 0 : ℝ) ≤ SC * wt z (F a)) ∧
  (∀ a, ∀ u ∈ F a, u.length = n.e ∧ ∀ x, some x ∈ u → x ∈ P) ∧
  (∀ a b, a ≠ b → bit n.R a b = true → ∀ u ∈ F a, ∀ v ∈ F b, PApart u v) ∧
  (∀ a, bit n.R a a = true → (F a).Pairwise PApart)

def Good (P : List ℕ) (z : ℝ) (n : Nd) : Prop := ∃ F, Fam P z n F

/-! ### Rows -/

/-- Two rows are apart if some child has different, apart cells there. -/
def sepRow : List Nd → List ℕ → List ℕ → Bool
  | c :: cs, x :: r, y :: s => (!(Nat.beq x y) && bit c.R x y) || sepRow cs r s
  | _, _, _ => false

/-- Every cell the row uses is apart inside. -/
def okRow : List Nd → List ℕ → Bool
  | [], [] => true
  | c :: cs, x :: r => bit c.R x x && okRow cs r
  | _, _ => false

def rowW : List Nd → List ℕ → ℕ
  | c :: cs, x :: r => c.w.getD x 0 * rowW cs r
  | _, _ => 1

/-- The lists a row picks from the families of the children. -/
def pick : List (ℕ → List (List (Option ℕ))) → List ℕ → List (List (List (Option ℕ)))
  | F :: Fs, x :: r => F x :: pick Fs r
  | _, _ => []

theorem row_wt {P : List ℕ} {z : ℝ} (hz : 0 ≤ z) : ∀ {cs : List Nd} {Fs : List (ℕ → List (List (Option ℕ)))},
    List.Forall₂ (Fam P z) cs Fs → ∀ r : List ℕ, r.length = cs.length →
      (rowW cs r : ℝ) ≤ (SC : ℝ) ^ cs.length * wt z (joinAll (pick Fs r))
  | _, _, .nil, r, _ => by simp [pick, joinAll, rowW, wt, spec]
  | _, _, .cons _ _, [], hl => by simp at hl
  | _, _, .cons (l₁ := cs) h hs, x :: r, hl => by
    have h1 := row_wt hz hs r (by simpa using hl)
    have h2 := h.1 x
    rw [wt_joinAll] at h1 ⊢
    simp only [pick, List.map_cons, List.prod_cons, rowW, Nat.cast_mul, List.length_cons, pow_succ]
    calc _ ≤ (SC * wt z _) * ((SC : ℝ) ^ cs.length * _) :=
          mul_le_mul h2 h1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (wt_nonneg hz _))
      _ = _ := by ring

theorem row_mem {P : List ℕ} {z : ℝ} : ∀ {cs : List Nd} {Fs : List (ℕ → List (List (Option ℕ)))},
    List.Forall₂ (Fam P z) cs Fs → ∀ r : List ℕ, r.length = cs.length → ∀ u ∈ joinAll (pick Fs r),
      u.length = (cs.map Nd.e).sum ∧ ∀ x, some x ∈ u → x ∈ P
  | _, _, .nil, r, _, u, hu => by
    simp only [pick, joinAll, List.mem_singleton] at hu
    subst hu; simp
  | _, _, .cons _ _, [], hl, _, _ => by simp at hl
  | _, _, .cons h hs, x :: r, hl, u, hu => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_joinAll_cons.mp hu
    obtain ⟨h1, h2⟩ := h.2.1 x a ha
    obtain ⟨h3, h4⟩ := row_mem hs r (by simpa using hl) b hb
    refine ⟨by simp [h1, h3], fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact h2 y hy
    · exact h4 y hy

theorem row_sep {P : List ℕ} {z : ℝ} : ∀ {cs : List Nd} {Fs : List (ℕ → List (List (Option ℕ)))},
    List.Forall₂ (Fam P z) cs Fs → ∀ r s : List ℕ, sepRow cs r s = true →
      ∀ u ∈ joinAll (pick Fs r), ∀ v ∈ joinAll (pick Fs s), PApart u v
  | _, _, .nil, _, _, h, _, _, _, _ => by simp [sepRow] at h
  | _, _, .cons _ _, [], _, h, _, _, _, _ => by simp [sepRow] at h
  | _, _, .cons _ _, _ :: _, [], h, _, _, _, _ => by simp [sepRow] at h
  | _, _, .cons h hs, x :: r, y :: s, hsep, u, hu, v, hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_joinAll_cons.mp hu
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_joinAll_cons.mp hv
    simp only [sepRow, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsep
    rcases hsep with ⟨h1, h2⟩ | h1
    · have hne : x ≠ y := fun e => by rw [e, Nat.beq_refl] at h1; exact absurd h1 (by simp)
      exact (h.2.2.1 x y hne h2 a ha a' ha').left _ _
    · exact PApart.right ((h.2.1 x a ha).1.trans (h.2.1 y a' ha').1.symm) (row_sep hs r s h1 b hb b' hb')

theorem row_ok {P : List ℕ} {z : ℝ} : ∀ {cs : List Nd} {Fs : List (ℕ → List (List (Option ℕ)))},
    List.Forall₂ (Fam P z) cs Fs → ∀ r : List ℕ, okRow cs r = true → (joinAll (pick Fs r)).Pairwise PApart
  | _, _, .nil, _, _ => by simp [pick, joinAll]
  | _, _, .cons _ _, [], h => by simp [okRow] at h
  | _, _, .cons h hs, x :: r, hok => by
    simp only [okRow, Bool.and_eq_true] at hok
    have h1 := h.2.2.2 x hok.1
    have h2 := row_ok hs r hok.2
    simp only [pick, joinAll]
    rw [List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact h2.imp fun hab => PApart.right rfl hab
    · refine h1.imp fun hab u hu v hv => ?_
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hv
      exact hab.left _ _

/-! ### One table -/

/-- All pairs inside a list. -/
def allPairs {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | x :: l => l.all (f x) && allPairs f l

theorem allPairs_iff {α : Type} (f : α → α → Bool) : ∀ l : List α, allPairs f l = true ↔ l.Pairwise fun x y => f x y = true
  | [] => by simp [allPairs]
  | x :: l => by simp [allPairs, allPairs_iff f l]

/-- The rows of cell `a`. -/
def cell {α : Type} (T : List (List α)) (a : ℕ) : List α := T.getD a []

/-- What a mask promises about the cells of a table, for a test `f` on rows and a test `g` on single rows. -/
def maskOK {α : Type} (f : α → α → Bool) (g : α → Bool) (T : List (List α)) (R : ℕ) : Bool :=
  (List.range 60).all fun a =>
    (!(R.testBit (60 * a + a)) || ((cell T a).all g && allPairs f (cell T a))) &&
    (List.range 60).all fun b => !(Nat.blt a b && R.testBit (60 * a + b)) || (cell T a).all fun r => (cell T b).all (f r)

theorem cell_empty {α : Type} {T : List (List α)} (hT : T.length = 60) {a : ℕ} (ha : ¬ a < 60) : cell T a = [] := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem maskOK_in {α : Type} {f : α → α → Bool} {g : α → Bool} {T : List (List α)} {R : ℕ} (hT : T.length = 60)
    (h : maskOK f g T R = true) (a : ℕ) (hb : bit R a a = true) :
    (∀ r ∈ cell T a, g r = true) ∧ (cell T a).Pairwise fun x y => f x y = true := by
  by_cases ha : a < 60
  · have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1
    have hb' : R.testBit (60 * a + a) = true := by simpa [bit] using hb
    rw [hb'] at h2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    exact ⟨List.all_eq_true.mp h2.1, (allPairs_iff f _).mp h2.2⟩
  · rw [cell_empty hT ha]; simp

theorem maskOK_lt {α : Type} {f : α → α → Bool} {g : α → Bool} {T : List (List α)} {R : ℕ} (hT : T.length = 60)
    (h : maskOK f g T R = true) {a b : ℕ} (hab : a < b) (hb : bit R a b = true) :
    ∀ r ∈ cell T a, ∀ s ∈ cell T b, f r s = true := by
  by_cases hb60 : b < 60
  · have h1 := List.all_eq_true.mp h a (List.mem_range.mpr (hab.trans hb60))
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 b (List.mem_range.mpr hb60)
    have hb' : R.testBit (60 * a + b) = true := by
      unfold bit at hb
      rwa [ite_eq_left (by rw [Nat.ble_eq]; exact hab.le)] at hb
    have hlt : Nat.blt a b = true := by rw [Nat.blt_eq]; exact hab
    rw [hb', hlt] at h2
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h2
    exact fun r hr s hs => List.all_eq_true.mp (List.all_eq_true.mp h2 r hr) s hs
  · rw [cell_empty hT hb60]; simp

/-- Entry by entry, the first list is at most the second. -/
def leAll : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: l, y :: m => Nat.ble x y && leAll l m
  | x :: l, [] => Nat.beq x 0 && leAll l []

theorem leAll_getD : ∀ {l m : List ℕ}, leAll l m = true → ∀ a, l.getD a 0 ≤ m.getD a 0
  | [], _, _, a => by simp
  | x :: l, y :: m, h, a => by
    simp only [leAll, Bool.and_eq_true, Nat.ble_eq] at h
    cases a with
    | zero => simpa using h.1
    | succ a => simpa using leAll_getD h.2 a
  | x :: l, [], h, a => by
    simp only [leAll, Bool.and_eq_true] at h
    cases a with
    | zero => simpa using Nat.eq_of_beq_eq_true h.1
    | succ a => simpa using leAll_getD h.2 a

theorem getD_map_mul (l : List ℕ) (c a : ℕ) : (l.map (· * c)).getD a 0 = l.getD a 0 * c := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[a]? <;> simp

theorem getD_set_ne (l : List ℕ) {a : ℕ} (h : a ≠ 59) : (l.set 59 0).getD a 0 = l.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem getD_map_cell {α : Type} (T : List (List α)) (f : List α → ℕ) (hf : f [] = 0) (a : ℕ) :
    (T.map f).getD a 0 = f (cell T a) := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[a]? <;> simp [hf]

/-- The full test of one table. -/
def chk (T : List (List (List ℕ))) (cs : List Nd) (n : Nd) : Bool :=
  Nat.beq T.length 60 && Nat.beq n.e (cs.map Nd.e).sum && T.all (fun c => c.all fun r => Nat.beq r.length cs.length) &&
  Nat.ble 1 cs.length && leAll ((n.w.set 59 0).map (· * SC ^ (cs.length - 1))) (T.map fun c => (c.map (rowW cs)).sum) && maskOK (sepRow cs) (okRow cs) T n.R

theorem forall₂_of_good {P : List ℕ} {z : ℝ} : ∀ {cs : List Nd}, (∀ c ∈ cs, Good P z c) → ∃ Fs, List.Forall₂ (Fam P z) cs Fs
  | [], _ => ⟨[], .nil⟩
  | c :: cs, h => by
    obtain ⟨F, hF⟩ := h c (by simp)
    obtain ⟨Fs, hFs⟩ := forall₂_of_good (cs := cs) fun d hd => h d (by simp [hd])
    exact ⟨F :: Fs, .cons hF hFs⟩

/-- The lists a table makes, and the word with nothing fixed in cell 59. -/
def fam (e : ℕ) (G : ℕ → List (List (Option ℕ))) (a : ℕ) : List (List (Option ℕ)) :=
  if a = 59 then [List.replicate e none] else G a

/-- Cell 59 is never promised to be apart from another cell, holds no row and weighs at most 1. -/
def free59 {α : Type} (T : List (List α)) (n : Nd) : Bool :=
  (cell T 59).isEmpty && Nat.ble (n.w.getD 59 0) SC && (List.range 59).all fun a => !(n.R.testBit (60 * a + 59))

theorem fam_ok {P : List ℕ} {z : ℝ} {n : Nd} {α : Type} {T : List (List α)} {G : ℕ → List (List (Option ℕ))}
    (hfree : free59 T n = true)
    (h1 : ∀ a, a ≠ 59 → (n.w.getD a 0 : ℝ) ≤ SC * wt z (G a))
    (h2 : ∀ a, ∀ u ∈ G a, u.length = n.e ∧ ∀ x, some x ∈ u → x ∈ P)
    (h3 : ∀ a b, a < b → bit n.R a b = true → ∀ u ∈ G a, ∀ v ∈ G b, PApart u v)
    (h4 : ∀ a, bit n.R a a = true → (G a).Pairwise PApart) (h5 : ∀ a, 60 ≤ a → G a = []) : Good P z n := by
  simp only [free59, Bool.and_eq_true, Nat.ble_eq] at hfree
  obtain ⟨⟨_, hw⟩, hR⟩ := hfree
  have hlt : ∀ a b, a < b → bit n.R a b = true → ∀ u ∈ fam n.e G a, ∀ v ∈ fam n.e G b, PApart u v := by
    intro a b hab hb
    by_cases hb59 : b = 59
    · subst hb59
      have := List.all_eq_true.mp hR a (List.mem_range.mpr hab)
      unfold bit at hb
      rw [ite_eq_left (by rw [Nat.ble_eq]; exact hab.le)] at hb
      rw [hb] at this
      simp at this
    · by_cases ha59 : a = 59
      · intro u _ v hv
        simp only [fam, hb59, ite_false] at hv
        rw [h5 b (by omega)] at hv
        simp at hv
      · simp only [fam, ha59, hb59, ite_false]
        exact h3 a b hab hb
  refine ⟨fam n.e G, fun a => ?_, fun a u hu => ?_, fun a b hab hb u hu v hv => ?_, fun a ha => ?_⟩
  · by_cases h : a = 59
    · subst h
      simp only [fam, ite_true, wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, spec_free, pow_zero]
      simpa using (Nat.cast_le (α := ℝ)).mpr hw
    · simpa only [fam, h, ite_false] using h1 a h
  · by_cases h : a = 59
    · simp only [fam, h, ite_true, List.mem_singleton] at hu
      subst hu
      exact ⟨by simp, fun x hx => by simpa using List.eq_of_mem_replicate hx⟩
    · simp only [fam, h, ite_false] at hu
      exact h2 a u hu
  · rcases lt_or_gt_of_ne hab with h | h
    · exact hlt a b h hb u hu v hv
    · exact (hlt b a h (by rw [bit_symm]; exact hb) v hv u hu).symm
  · by_cases h : a = 59
    · simp [fam, h]
    · simpa only [fam, h, ite_false] using h4 a ha

theorem good_step (P : List ℕ) {z : ℝ} (hz : 0 ≤ z) (T : List (List (List ℕ))) (cs : List Nd) (n : Nd)
    (hcs : ∀ c ∈ cs, Good P z c) (h : chk T cs n = true) (hfree : free59 T n = true) : Good P z n := by
  obtain ⟨Fs, hFs⟩ := forall₂_of_good hcs
  simp only [chk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h60, he⟩, hlen⟩, hk⟩, hw⟩, hm⟩ := h
  have hT : T.length = 60 := Nat.eq_of_beq_eq_true h60
  have he : n.e = (cs.map Nd.e).sum := Nat.eq_of_beq_eq_true he
  have hrow : ∀ a, ∀ r ∈ cell T a, r.length = cs.length := by
    intro a r hr
    by_cases ha : a < 60
    · have : cell T a ∈ T := by
        unfold cell
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hlen _ this) r hr)
    · rw [cell_empty hT ha] at hr; simp at hr
  refine fam_ok (G := fun a => (cell T a).flatMap fun r => joinAll (pick Fs r)) hfree ?_ ?_ ?_ ?_ ?_
  · intro a ha59
    have h1 := leAll_getD hw a
    rw [getD_map_mul, getD_set_ne _ ha59, getD_map_cell T _ (by simp)] at h1
    have h2 : (((cell T a).map (rowW cs)).sum : ℝ) ≤
        (SC : ℝ) ^ cs.length * wt z ((cell T a).flatMap fun r => joinAll (pick Fs r)) := by
      rw [wt_flatMap, ← List.sum_map_mul_left, Nat.cast_list_sum, List.map_map]
      exact List.sum_le_sum fun r hr => row_wt hz hFs r (hrow a r hr)
    have h3 : (n.w.getD a 0 : ℝ) * (SC : ℝ) ^ (cs.length - 1) ≤ (((cell T a).map (rowW cs)).sum : ℕ) := by
      exact_mod_cast h1
    have hS : (0 : ℝ) < (SC : ℝ) ^ (cs.length - 1) := pow_pos (by norm_num [SC]) _
    have e : (SC : ℝ) ^ cs.length = SC * (SC : ℝ) ^ (cs.length - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e] at h2
    refine le_of_mul_le_mul_right (h3.trans (h2.trans (le_of_eq ?_))) hS
    ring
  · intro a u hu
    obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
    rw [he]
    exact row_mem hFs r (hrow a r hr) u hu
  · intro a b hab hb u hu v hv
    obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨s, hs, hv⟩ := List.mem_flatMap.mp hv
    exact row_sep hFs r s (maskOK_lt hT hm hab hb r hr s hs) u hu v hv
  · intro a ha
    obtain ⟨h1, h2⟩ := maskOK_in hT hm a ha
    rw [List.pairwise_flatMap]
    exact ⟨fun r hr => row_ok hFs r (h1 r hr), h2.imp fun hrs => row_sep hFs _ _ hrs⟩
  · intro a ha
    simp [cell_empty hT (by omega : ¬ a < 60)]

/-! ### The base -/

/-- `q / p` is the weight of one block. -/
def chkBase (P : List ℕ) (p q : ℕ) (B : List (List ℕ)) (n : Nd) : Bool :=
  Nat.beq B.length 60 && Nat.beq n.e 1 && B.all (fun c => c.all fun x => P.any (Nat.beq x)) &&
  leAll ((n.w.set 59 0).map (· * p)) (B.map fun c => if c.length = 0 then 0 else c.length * (q * SC)) && free59 B n &&
  maskOK (fun x y => !(clash x y)) (fun _ => true) B n.R

theorem good_base (P : List ℕ) {p q : ℕ} (hp : 0 < p) (B : List (List ℕ)) (n : Nd)
    (h : chkBase P p q B n = true) : Good P ((q : ℝ) / p) n := by
  simp only [chkBase, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h60, he⟩, hP⟩, hw⟩, hfree⟩, hm⟩ := h
  have hT : B.length = 60 := Nat.eq_of_beq_eq_true h60
  have he : n.e = 1 := Nat.eq_of_beq_eq_true he
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine fam_ok (G := fun a => (cell B a).map fun x => [some x]) hfree ?_ ?_ ?_ ?_ ?_
  · intro a ha59
    have h1 := leAll_getD hw a
    rw [getD_map_mul, getD_set_ne _ ha59, getD_map_cell B _ (by simp)] at h1
    have h2 : n.w.getD a 0 * p ≤ (cell B a).length * (q * SC) := by
      refine h1.trans ?_
      split <;> simp_all
    have h3 : (n.w.getD a 0 : ℝ) * p ≤ (cell B a).length * (q * SC) := by exact_mod_cast h2
    have e : wt ((q : ℝ) / p) ((cell B a).map fun x => [some x]) = (cell B a).length * ((q : ℝ) / p) := by
      simp [wt, spec, List.map_map, Function.comp_def]
    rw [e, ← le_div_iff₀ hp'] at *
    refine h3.trans (le_of_eq ?_)
    ring
  · intro a u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    refine ⟨by simp [he], fun y hy => ?_⟩
    rw [List.mem_singleton, Option.some.injEq] at hy
    subst hy
    by_cases ha : a < 60
    · have : cell B a ∈ B := by
        unfold cell
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      obtain ⟨z, hz, hyz⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hP _ this) y hx)
      rw [Nat.eq_of_beq_eq_true hyz]; exact hz
    · rw [cell_empty hT ha] at hx; simp at hx
  · intro a b hab hb u hu v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    exact Or.inl ⟨x, y, rfl, rfl, by simpa using maskOK_lt hT hm hab hb x hx y hy⟩
  · intro a ha
    rw [List.pairwise_map]
    exact (maskOK_in hT hm a ha).2.imp fun hxy => Or.inl ⟨_, _, rfl, rfl, by simpa using hxy⟩
  · intro a ha
    simp [cell_empty hT (by omega : ¬ a < 60)]

theorem good_final (P : List ℕ) {z : ℝ} (n : Nd) (h : Good P z n) (hb : bit n.R 0 0 = true) (hw : SC < n.w.getD 0 0) :
    ∃ C : List (List (Option ℕ)), 1 < wt z C ∧ (∀ u ∈ C, u.length = n.e ∧ ∀ x, some x ∈ u → x ∈ P) ∧
      C.Pairwise PApart := by
  obtain ⟨F, h1, h2, _, h4⟩ := h
  refine ⟨F 0, ?_, h2 0, h4 0 hb⟩
  have h3 := h1 0
  have h5 : (SC : ℝ) < (n.w.getD 0 0 : ℝ) := by exact_mod_cast hw
  have hS : (0 : ℝ) < SC := by norm_num [SC]
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact h5.trans_le h3) hS.le

end C13
