import C13.Final
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! From a code with free places to the capacity.

`final` gives partial words over the pool blocks, pairwise apart, of total weight above 1 at the rate `T` per block.
Filling the free places and everything after them with shorter sets gives sets of pool words of every length `k` with at
least `T^k / T^e` words (`seq`). A block stands for 169 words of six letters, one for each pair `(a, c)` modulo 13. They
are pairwise not confusable, and words of blocks that are apart are not confusable either (Buys, Polak, Zuiddam). So `N`
blocks give at least `(169 T)^N / T^e` words of `6 N` letters. Hence `169 T ≤ Θ(C₁₃)^6`. -/

set_option maxRecDepth 10000

namespace C13

/-! ### The capacity of the 13-cycle -/

/-- Equal or neighbours in the 13-cycle. -/
def adjC13 (a b : Fin 13) : Prop := a = b ∨ (a.val + 1) % 13 = b.val ∨ (b.val + 1) % 13 = a.val

instance (a b : Fin 13) : Decidable (adjC13 a b) := by unfold adjC13; infer_instance

/-- `adjC13` is Mathlib's cycle graph on 13 vertices, with equality added. -/
theorem adjC13_iff (a b : Fin 13) : adjC13 a b ↔ a = b ∨ (SimpleGraph.cycleGraph 13).Adj a b := by
  revert a b; decide

theorem adjC13_refl (a : Fin 13) : adjC13 a a := Or.inl rfl

/-- Adjacency in the `n`-fold strong product of the 13-cycle. -/
def StrongAdj {n : ℕ} (u v : Fin n → Fin 13) : Prop := u ≠ v ∧ ∀ i, adjC13 (u i) (v i)

def IsIndepSet (n : ℕ) (S : Finset (Fin n → Fin 13)) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ StrongAdj u v

/-- The independence number of the `n`-fold strong product. -/
noncomputable def maxIndepSet (n : ℕ) : ℕ := sSup {k | ∃ S : Finset (Fin n → Fin 13), IsIndepSet n S ∧ S.card = k}

/-- Shannon capacity of the 13-cycle: the supremum over `n ≥ 1` of the `n`-th root of `maxIndepSet n`. -/
noncomputable def shannonCapacityC13 : ℝ := ⨆ n : ℕ+, (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)

theorem card_le_pow {n : ℕ} (S : Finset (Fin n → Fin 13)) : S.card ≤ 13 ^ n := by
  calc S.card ≤ Fintype.card (Fin n → Fin 13) := Finset.card_le_univ S
    _ = 13 ^ n := by simp

theorem maxIndepSet_le_pow (n : ℕ) : maxIndepSet n ≤ 13 ^ n := by
  refine csSup_le ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩ ?_
  rintro k ⟨S, _, rfl⟩
  exact card_le_pow S

theorem card_le_maxIndepSet {n : ℕ} {S : Finset (Fin n → Fin 13)} (hS : IsIndepSet n S) : S.card ≤ maxIndepSet n := by
  refine le_csSup ⟨13 ^ n, ?_⟩ ⟨S, hS, rfl⟩
  rintro k ⟨T, _, rfl⟩
  exact card_le_pow T

theorem capacity_bddAbove : BddAbove (Set.range fun n : ℕ+ => (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)) := by
  refine ⟨13, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : (0 : ℝ) < (n.val : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹) ≤ ((13 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast maxIndepSet_le_pow n.val) (inv_nonneg.mpr hn.le)
  have h2 : ((13 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) = 13 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn.ne', Real.rpow_one]
  exact h1.trans h2.le

/-! ### Pool words of every length -/

/-- A pool block. -/
abbrev Ltr := {x : ℕ // x ∈ POOL}

def Far {k : ℕ} (u v : Fin k → ℕ) : Prop := ∃ i, clash (u i) (v i) = false

/-- Two block words are apart: some place holds blocks that are not confusable. -/
def Apart : List ℕ → List ℕ → Prop
  | x :: u, y :: v => clash x y = false ∨ Apart u v
  | _, _ => False

theorem Apart.far : ∀ {u v : List ℕ}, Apart u v → ∃ i, ∃ h : i < u.length, ∃ h' : i < v.length, clash u[i] v[i] = false
  | x :: u, y :: v, h => by
    rcases h with h | h
    · exact ⟨0, by simp, by simp, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := Apart.far h
      exact ⟨i + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | [], _, h => by simp [Apart] at h
  | _ :: _, [], h => by simp [Apart] at h

theorem clash_refl (x : ℕ) : clash x x = true := by simp [clash, near, cA, cB, df]

/-- Every pair of different words is apart. -/
def LIndep (k : ℕ) (S : Finset (Fin k → Ltr)) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Far (fun i => (u i).1) fun i => (v i).1

/-- Lists of pool words of one length, pairwise apart. -/
def LL (k m : ℕ) : Prop := ∃ S : List (List ℕ), S.length = m ∧ (∀ u ∈ S, u.length = k ∧ ∀ x ∈ u, x ∈ POOL) ∧ S.Pairwise Apart

/-- Put the letters of `w` on the free places of `u`, the rest of `w` behind. -/
def fill : List (Option ℕ) → List ℕ → List ℕ
  | [], w => w
  | some a :: u, w => a :: fill u w
  | none :: u, x :: w => x :: fill u w
  | none :: _, [] => []

theorem spec_le : ∀ u : List (Option ℕ), spec u ≤ u.length
  | [] => by simp [spec]
  | none :: u => by simp only [spec, List.length_cons]; have := spec_le u; omega
  | some _ :: u => by simp only [spec, List.length_cons]; have := spec_le u; omega

theorem fill_length : ∀ (u : List (Option ℕ)) (w : List ℕ), u.length ≤ w.length + spec u →
    (fill u w).length = w.length + spec u
  | [], w, _ => by simp [fill, spec]
  | some a :: u, w, h => by
    simp only [List.length_cons, spec] at h
    simp only [fill, spec, List.length_cons, fill_length u w (by omega)]
    omega
  | none :: u, x :: w, h => by
    simp only [List.length_cons, spec] at h
    simp only [fill, spec, List.length_cons, fill_length u w (by omega)]
    omega
  | none :: u, [], h => by
    have := spec_le u
    simp only [List.length_cons, List.length_nil, spec] at h
    omega

theorem fill_mem {P : List ℕ} : ∀ (u : List (Option ℕ)) (w : List ℕ), (∀ x, some x ∈ u → x ∈ P) → (∀ x ∈ w, x ∈ P) →
    ∀ x ∈ fill u w, x ∈ P
  | [], _, _, hw => hw
  | some a :: u, w, hu, hw => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu _ (by simp)
    · exact fill_mem u w (fun y hy => hu y (by simp [hy])) hw x hx
  | none :: u, y :: w, hu, hw => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hw _ (by simp)
    · exact fill_mem u w (fun z hz => hu z (by simp [hz])) (fun z hz => hw z (by simp [hz])) x hx
  | none :: _, [], _, _ => by simp [fill]

/-- Same partial word, different fillings. -/
theorem fill_apart_same : ∀ (u : List (Option ℕ)) {w w' : List ℕ}, u.length ≤ w.length + spec u → w.length = w'.length →
    Apart w w' → Apart (fill u w) (fill u w')
  | [], _, _, _, _, h => h
  | some a :: u, w, w', hl, he, h => by
    simp only [List.length_cons, spec] at hl
    exact Or.inr (fill_apart_same u (by omega) he h)
  | none :: u, x :: w, y :: w', hl, he, h => by
    simp only [List.length_cons, spec] at hl he
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (fill_apart_same u (by omega) (by omega) h)
  | none :: _, [], _, _, _, h => by simp [Apart] at h
  | none :: _, _ :: _, [], _, _, h => by simp [Apart] at h

/-- Different partial words, any fillings that reach the end. -/
theorem fill_apart : ∀ {u v : List (Option ℕ)} {w w' : List ℕ}, u.length ≤ w.length + spec u →
    v.length ≤ w'.length + spec v → PApart u v → Apart (fill u w) (fill v w')
  | x :: u, y :: v, w, w', h1, h2, h => by
    have s1 := spec_le u
    have s2 := spec_le v
    rcases h with ⟨a, b, rfl, rfl, hab⟩ | h
    · exact Or.inl hab
    · cases x with
      | some a =>
        simp only [List.length_cons, spec] at h1
        cases y with
        | some b =>
          simp only [List.length_cons, spec] at h2
          exact Or.inr (fill_apart (by omega) (by omega) h)
        | none =>
          simp only [List.length_cons, spec] at h2
          cases w' with
          | nil => simp only [List.length_nil] at h2; omega
          | cons q w' =>
            simp only [List.length_cons] at h2
            exact Or.inr (fill_apart (by omega) (by omega) h)
      | none =>
        simp only [List.length_cons, spec] at h1
        cases w with
        | nil => simp only [List.length_nil] at h1; omega
        | cons p w =>
          simp only [List.length_cons] at h1
          cases y with
          | some b =>
            simp only [List.length_cons, spec] at h2
            exact Or.inr (fill_apart (by omega) (by omega) h)
          | none =>
            simp only [List.length_cons, spec] at h2
            cases w' with
            | nil => simp only [List.length_nil] at h2; omega
            | cons q w' =>
              simp only [List.length_cons] at h2
              exact Or.inr (fill_apart (by omega) (by omega) h)
  | [], _, _, _, _, _, h => by simp [PApart] at h
  | _ :: _, [], _, _, _, _, h => by simp [PApart] at h

theorem not_papart_of_spec : ∀ {u v : List (Option ℕ)}, spec u = 0 → ¬ PApart u v
  | [], _, _, h => by simp [PApart] at h
  | none :: u, y :: v, hs, h => by
    rcases h with ⟨a, b, h1, _⟩ | h
    · simp at h1
    · exact not_papart_of_spec (u := u) (by simpa [spec] using hs) h
  | some _ :: _, _, hs, _ => by simp [spec] at hs
  | none :: _, [], _, h => by simp [PApart] at h

/-- In a code of weight above 1 every word fixes a block. -/
theorem spec_pos {z : ℝ} {C : List (List (Option ℕ))} (hC : C.Pairwise PApart) (hw : 1 < wt z C) :
    ∀ u ∈ C, 0 < spec u := by
  intro u hu
  rcases Nat.eq_zero_or_pos (spec u) with h0 | h
  swap
  · exact h
  exfalso
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hu
  rw [List.pairwise_append] at hC
  have hr : r = [] := by
    rcases r with _ | ⟨v, r⟩
    · rfl
    · exact absurd ((List.pairwise_cons.mp hC.2.1).1 v (by simp)) (not_papart_of_spec h0)
  have hl : l = [] := by
    rcases l with _ | ⟨v, l⟩
    · rfl
    · exact absurd (hC.2.2 v (by simp) u (by simp)).symm (not_papart_of_spec h0)
  subst hr hl
  simp [wt, h0] at hw

theorem wt_attach (z : ℝ) (C : List (List (Option ℕ))) : wt z C = (C.attach.map fun u => z ^ spec u.1).sum := by
  unfold wt
  rw [← List.attach_map_subtype_val C, List.map_map]
  simp [Function.comp_def]

theorem LL.pad (r : ℕ) : LL r 1 :=
  ⟨[List.replicate r (POOL.headD 0)], rfl, fun u hu => by
    rw [List.mem_singleton] at hu
    subst hu
    exact ⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide +kernel⟩, by simp⟩

/-- Lists of words as a finite set of functions. -/
theorem LL.finset {k m : ℕ} (h : LL k m) : ∃ S : Finset (Fin k → Ltr), LIndep k S ∧ S.card = m := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := h
  let g : {u // u ∈ S} → Fin k → Ltr := fun u i =>
    ⟨u.1[i.1]'(by rw [(h2 u.1 u.2).1]; exact i.2), (h2 u.1 u.2).2 _ (List.getElem_mem _)⟩
  have hfar : ∀ u v : {u // u ∈ S}, Apart u.1 v.1 → Far (fun i => (g u i).1) fun i => (g v i).1 := by
    intro u v huv
    obtain ⟨i, h, h', hi⟩ := huv.far
    exact ⟨⟨i, by rw [← (h2 u.1 u.2).1]; exact h⟩, hi⟩
  have hp : (S.attach.map g).Pairwise fun u v => Far (fun i => (u i).1) fun i => (v i).1 := by
    rw [List.pairwise_map]
    have : S.attach.Pairwise fun u v => Apart u.1 v.1 := by
      rw [← List.pairwise_map (f := Subtype.val) (R := Apart), List.attach_map_subtype_val]
      exact h3
    exact this.imp fun h => hfar _ _ h
  have hirr : ∀ u : Fin k → Ltr, ¬ Far (fun i => (u i).1) fun i => (u i).1 := by
    rintro u ⟨i, hi⟩
    rw [clash_refl] at hi
    exact absurd hi (by simp)
  have hnd : (S.attach.map g).Nodup := hp.imp fun {u v} h e => by subst e; exact hirr _ h
  refine ⟨(S.attach.map g).toFinset, ?_, ?_⟩
  · intro u hu v hv hne
    have : Std.Symm fun u v : Fin k → Ltr => Far (fun i => (u i).1) fun i => (v i).1 :=
      ⟨fun _ _ ⟨i, hi⟩ => ⟨i, by rw [clash_symm]; exact hi⟩⟩
    exact hp.forall (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hne
  · rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_attach, h1]

/-- A code of weight above 1 gives pool words of every length `k`, at least `T^k / T^e` of them. -/
theorem LL_of_code {T : ℝ} (hT : 1 ≤ T) {e : ℕ} {C : List (List (Option ℕ))} (hw : 1 < wt T⁻¹ C)
    (hC : ∀ u ∈ C, u.length = e ∧ ∀ x, some x ∈ u → x ∈ POOL) (hp : C.Pairwise PApart) :
    ∀ k, ∃ m, LL k m ∧ T ^ k ≤ T ^ e * (m : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hpos := spec_pos hp hw
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < e
    · exact ⟨1, LL.pad k, by simpa using pow_le_pow_right₀ hT hk.le⟩
    push Not at hk
    have hs : ∀ u ∈ C, spec u ≤ k := fun u hu => (spec_le u).trans ((hC u hu).1.le.trans hk)
    have hst : ∀ u : {u // u ∈ C}, ∃ S : List (List ℕ),
        (∀ w ∈ S, w.length = k - spec u.1 ∧ ∀ x ∈ w, x ∈ POOL) ∧ S.Pairwise Apart ∧
        T ^ (k - spec u.1) ≤ T ^ e * (S.length : ℝ) := by
      intro u
      obtain ⟨m, ⟨S, h1, h2, h3⟩, h4⟩ := ih (k - spec u.1) (by have := hpos u.1 u.2; have := hs u.1 u.2; omega)
      exact ⟨S, h2, h3, by rw [h1]; exact h4⟩
    choose S hS1 hS2 hS3 using hst
    have hlen : ∀ u : {u // u ∈ C}, ∀ w ∈ S u, u.1.length ≤ w.length + spec u.1 := by
      intro u w hw
      have := (hS1 u w hw).1; have := (hC u.1 u.2).1; have := hs u.1 u.2
      omega
    refine ⟨_, ⟨C.attach.flatMap fun u => (S u).map (fill u.1), rfl, ?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨u, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      refine ⟨?_, fill_mem _ _ (hC u.1 u.2).2 (hS1 u w hw).2⟩
      rw [fill_length _ _ (hlen u w hw), (hS1 u w hw).1]
      have := hs u.1 u.2
      omega
    · rw [List.pairwise_flatMap]
      constructor
      · intro u _
        rw [List.pairwise_map]
        refine (hS2 u).imp_of_mem fun {w w'} h h' hww => ?_
        exact fill_apart_same _ (hlen u w h) ((hS1 u w h).1.trans (hS1 u w' h').1.symm) hww
      · have hp' : C.attach.Pairwise fun u v => PApart u.1 v.1 := by
          rw [← List.pairwise_map (f := Subtype.val) (R := PApart), List.attach_map_subtype_val]
          exact hp
        refine hp'.imp fun {u v} huv x hx y hy => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hy
        exact fill_apart (hlen u w hw) (hlen v w' hw') huv
    · rw [List.length_flatMap, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
      have h1 : T ^ k ≤ (C.attach.map fun u => T ^ (k - spec u.1)).sum := by
        have h2 : (C.attach.map fun u => T ^ (k - spec u.1)).sum = T ^ k * wt T⁻¹ C := by
          rw [wt_attach, ← List.sum_map_mul_left]
          congr 1
          refine List.map_congr_left fun u _ => ?_
          rw [inv_pow, pow_sub₀ _ hT0.ne' (hs u.1 u.2)]
        rw [h2]
        exact le_mul_of_one_le_right (pow_nonneg hT0.le _) hw.le
      refine h1.trans (List.sum_le_sum fun u _ => ?_)
      simpa using hS3 u

theorem seq {T : ℝ} (hT : 1 ≤ T) {e : ℕ} {C : List (List (Option ℕ))} (hw : 1 < wt T⁻¹ C)
    (hC : ∀ u ∈ C, u.length = e ∧ ∀ x, some x ∈ u → x ∈ POOL) (hp : C.Pairwise PApart) (k : ℕ) :
    ∃ S : Finset (Fin k → Ltr), LIndep k S ∧ T ^ k ≤ T ^ e * (S.card : ℝ) := by
  obtain ⟨m, h, hm⟩ := LL_of_code hT hw hC hp k
  obtain ⟨S, hS, hc⟩ := h.finset
  exact ⟨S, hS, by rw [hc]; exact hm⟩

/-! ### The 169 words of a block -/

/-- The six letters of word `(a, c)` of block `x`. -/
def let6 (x : ℕ) (a c : Fin 13) (i : Fin 6) : ℕ :=
  match i with
  | 0 => a.val
  | 1 => x / 2197 + 2 * a.val
  | 2 => c.val
  | 3 => x / 169 + 11 * c.val
  | 4 => x / 13
  | 5 => x + a.val

def dig (x : ℕ) (a c : Fin 13) (i : Fin 6) : Fin 13 := ⟨let6 x a c i % 13, Nat.mod_lt _ (by norm_num)⟩

theorem adj_iff (x y : ℕ) : adjC13 ⟨x % 13, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 13, Nat.mod_lt _ (by norm_num)⟩ ↔
    (df x y ≤ 1 ∨ df x y = 12) := by
  simp only [adjC13, Fin.mk.injEq, df]
  omega

theorem df_add (x y a b : ℕ) : df (x + a) (y + b) = (df x y + df a b) % 13 := by unfold df; omega

theorem df_mul2 (a b : ℕ) : df (2 * a) (2 * b) = (2 * df a b) % 13 := by unfold df; omega

theorem df_mul11 (a b : ℕ) : df (11 * a) (11 * b) = (11 * df a b) % 13 := by unfold df; omega

theorem box_B' : ∀ p q d : Fin 13, (d.val ≤ 1 ∨ d.val = 12) →
    ((p.val + (2 * d.val) % 13) % 13 ≤ 1 ∨ (p.val + (2 * d.val) % 13) % 13 = 12) →
    ((q.val + d.val) % 13 ≤ 1 ∨ (q.val + d.val) % 13 = 12) → cB p.val q.val = true := by decide +kernel

theorem box_B (p : ℕ) (hp : p < 13) (q : ℕ) (hq : q < 13) (d : ℕ) (hd : d < 13) (h : d ≤ 1 ∨ d = 12)
    (h1 : (p + (2 * d) % 13) % 13 ≤ 1 ∨ (p + (2 * d) % 13) % 13 = 12)
    (h2 : (q + d) % 13 ≤ 1 ∨ (q + d) % 13 = 12) : cB p q = true :=
  box_B' ⟨p, hp⟩ ⟨q, hq⟩ ⟨d, hd⟩ h h1 h2

theorem box_A : ∀ p < 13, ∀ d < 13, (d ≤ 1 ∨ d = 12) → ((p + (11 * d) % 13) % 13 ≤ 1 ∨ (p + (11 * d) % 13) % 13 = 12) →
    cA p = true := by decide +kernel

theorem near_of_df {x y : ℕ} (h : df x y ≤ 1 ∨ df x y = 12) : near x y = true := by
  unfold df at h
  simp only [near, Bool.or_eq_true, beq_iff_eq]
  omega

/-- Words of blocks that are apart are not confusable. -/
theorem fiber_far {x y : ℕ} (a c a' c' : Fin 13) (h : ∀ i, adjC13 (dig x a c i) (dig y a' c' i)) : clash x y = true := by
  have h0 := (adj_iff _ _).mp (h 0)
  have h1 := (adj_iff _ _).mp (h 1)
  have h2 := (adj_iff _ _).mp (h 2)
  have h3 := (adj_iff _ _).mp (h 3)
  have h4 := (adj_iff _ _).mp (h 4)
  have h5 := (adj_iff _ _).mp (h 5)
  simp only [let6] at h0 h1 h2 h3 h4 h5
  rw [df_add, df_mul2] at h1
  rw [df_add, df_mul11] at h3
  rw [df_add] at h5
  unfold clash
  rw [near_of_df h4, box_A _ (df_lt _ _) _ (df_lt _ _) h2 h3, box_B _ (df_lt _ _) _ (df_lt _ _) _ (df_lt _ _) h0 h1 h5]
  rfl

theorem same_box : ∀ a a' : Fin 13, (df a.val a'.val ≤ 1 ∨ df a.val a'.val = 12) →
    ((2 * df a.val a'.val) % 13 ≤ 1 ∨ (2 * df a.val a'.val) % 13 = 12) → a = a' := by decide +kernel

theorem same_box' : ∀ a a' : Fin 13, (df a.val a'.val ≤ 1 ∨ df a.val a'.val = 12) →
    ((11 * df a.val a'.val) % 13 ≤ 1 ∨ (11 * df a.val a'.val) % 13 = 12) → a = a' := by decide +kernel

theorem df_self (x : ℕ) : df x x = 0 := by unfold df; omega

/-- Different words of one block are not confusable. -/
theorem fiber_same {x : ℕ} {a c a' c' : Fin 13} (h : ∀ i, adjC13 (dig x a c i) (dig x a' c' i)) : a = a' ∧ c = c' := by
  have h0 := (adj_iff _ _).mp (h 0)
  have h1 := (adj_iff _ _).mp (h 1)
  have h2 := (adj_iff _ _).mp (h 2)
  have h3 := (adj_iff _ _).mp (h 3)
  simp only [let6] at h0 h1 h2 h3
  rw [df_add, df_mul2, df_self, Nat.zero_add, Nat.mod_mod] at h1
  rw [df_add, df_mul11, df_self, Nat.zero_add, Nat.mod_mod] at h3
  exact ⟨same_box _ _ h0 h1, same_box' _ _ h2 h3⟩

section mix
variable {N : ℕ}

/-- Spell each block out as six letters, with a free choice of the pair `(a, c)` in each. -/
def enc (p : (Fin N → Ltr) × (Fin N → Fin 13 × Fin 13)) : Fin (N * 6) → Fin 13 := fun k =>
  dig (p.1 (finProdFinEquiv.symm k).1).1 (p.2 (finProdFinEquiv.symm k).1).1 (p.2 (finProdFinEquiv.symm k).1).2 (finProdFinEquiv.symm k).2

theorem enc_sep {S : Finset (Fin N → Ltr)} (hS : LIndep N S) {p q : (Fin N → Ltr) × (Fin N → Fin 13 × Fin 13)}
    (hp : p.1 ∈ S) (hq : q.1 ∈ S) (h : ∀ k, adjC13 (enc p k) (enc q k)) : p = q := by
  have hg : ∀ g i, adjC13 (dig (p.1 g).1 (p.2 g).1 (p.2 g).2 i) (dig (q.1 g).1 (q.2 g).1 (q.2 g).2 i) := by
    intro g i
    simpa [enc] using h (finProdFinEquiv (g, i))
  have h1 : p.1 = q.1 := by
    by_contra hne
    obtain ⟨g, hf⟩ := hS _ hp _ hq hne
    rw [fiber_far _ _ _ _ (hg g)] at hf
    exact absurd hf (by simp)
  have h2 : p.2 = q.2 := by
    funext g
    have := hg g
    rw [h1] at this
    obtain ⟨h3, h4⟩ := fiber_same this
    exact Prod.ext h3 h4
  exact Prod.ext h1 h2

noncomputable def big (S : Finset (Fin N → Ltr)) : Finset (Fin (N * 6) → Fin 13) :=
  (S ×ˢ (Finset.univ : Finset (Fin N → Fin 13 × Fin 13))).image enc

theorem big_ok {S : Finset (Fin N → Ltr)} (hS : LIndep N S) : IsIndepSet (N * 6) (big S) ∧ (big S).card = S.card * 169 ^ N := by
  constructor
  · intro x hx y hy hadj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hadj.1 (by rw [enc_sep hS (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1 hadj.2])
  · unfold big
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    intro p hp q hq he
    exact enc_sep hS (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1 fun k => by rw [show enc p = enc q from he]; exact adjC13_refl _

end mix

/-! ### The bound -/

theorem capacity_gt {T : ℝ} (hT : 1 ≤ T) {e : ℕ} {C : List (List (Option ℕ))} (hw : 1 < wt T⁻¹ C)
    (hC : ∀ u ∈ C, u.length = e ∧ ∀ x, some x ∈ u → x ∈ POOL) (hp : C.Pairwise PApart) {R : ℝ} (hR : 0 < R)
    (hR6 : R ^ 6 < 169 * T) : R < shannonCapacityC13 := by
  choose SS hSS hb using seq hT hw hC hp
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hTn : 0 < T ^ e := pow_pos hT0 _
  have hR60 : 0 < R ^ 6 := pow_pos hR 6
  set a : ℝ := (169 * T) / R ^ 6
  have ha : 1 < a := (one_lt_div hR60).mpr hR6
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (T ^ e) ha
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN
      exact absurd hN (not_lt.mpr (one_le_pow₀ hT))
    · exact h
  obtain ⟨hind, hcard⟩ := big_ok (hSS N)
  have hsum : (169 * T) ^ N ≤ T ^ e * ((big (SS N)).card : ℝ) := by
    rw [hcard, mul_pow]
    push_cast
    calc (169 : ℝ) ^ N * T ^ N ≤ 169 ^ N * (T ^ e * ((SS N).card : ℝ)) := mul_le_mul_of_nonneg_left (hb N) (by positivity)
      _ = _ := by ring
  have hlt : R ^ (N * 6) < ((big (SS N)).card : ℝ) := by
    have e1 : (169 * T) ^ N = a ^ N * (R ^ 6) ^ N := by
      rw [← mul_pow, show a * R ^ 6 = 169 * T from div_mul_cancel₀ _ hR60.ne']
    have h3 : T ^ e * (R ^ 6) ^ N < a ^ N * (R ^ 6) ^ N := mul_lt_mul_of_pos_right hN (pow_pos hR60 N)
    rw [← e1] at h3
    have h5 := lt_of_mul_lt_mul_left (lt_of_lt_of_le h3 hsum) hTn.le
    rwa [← pow_mul, mul_comm 6 N] at h5
  have hmax : R ^ (N * 6) < (maxIndepSet (N * 6) : ℝ) := lt_of_lt_of_le hlt (by exact_mod_cast card_le_maxIndepSet hind)
  have hd : 0 < N * 6 := Nat.mul_pos hNpos (by norm_num)
  have hd' : (0 : ℝ) < ((N * 6 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hroot := Real.rpow_lt_rpow (pow_nonneg hR.le (N * 6)) hmax (inv_pos.mpr hd')
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_inv_cancel₀ hd'.ne', Real.rpow_one] at hroot
  exact lt_of_lt_of_le hroot (le_ciSup capacity_bddAbove ⟨N * 6, hd⟩)

/-- **The Shannon capacity of the 13-cycle is above 6.30297788834428154117.** -/
theorem c13_bound : (630297788834428154117 / 10 ^ 20 : ℝ) < shannonCapacityC13 := by
  have hD : (0 : ℝ) < tDen := by norm_num [tDen]
  have hT : (1 : ℝ) ≤ (tNum : ℝ) / tDen := (one_le_div hD).mpr (by exact_mod_cast t_ge)
  obtain ⟨C, hw, hC, hp⟩ := final
  have hi : ((tNum : ℝ) / tDen)⁻¹ = (tDen : ℝ) / tNum := inv_div _ _
  refine capacity_gt hT (by rw [hi]; exact hw) hC hp (by norm_num) ?_
  have h : (rNum : ℝ) ^ 6 * tDen < (169 * tNum) * (rDen : ℝ) ^ 6 := by exact_mod_cast r_lt
  have hr : (630297788834428154117 / 10 ^ 20 : ℝ) = (rNum : ℝ) / rDen := by norm_num [rNum, rDen]
  have hrD : (0 : ℝ) < (rDen : ℝ) ^ 6 := by norm_num [rDen]
  rw [hr, div_pow, div_lt_iff₀ hrD]
  have e : 169 * ((tNum : ℝ) / tDen) * (rDen : ℝ) ^ 6 = (169 * tNum) * (rDen : ℝ) ^ 6 / tDen := by ring
  rw [e, lt_div_iff₀ hD]
  exact h

end C13

#print axioms C13.c13_bound
