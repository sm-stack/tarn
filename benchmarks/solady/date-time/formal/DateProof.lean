-- SPDX-License-Identifier: MIT
/- That the two conversions of Main.lean are the Gregorian calendar: the day
   after a date has the next number, 1970-01-01 is 0, and each undoes the other
   in the range that Solady supports. Numbers here are natural numbers, and
   the last part says that no step of the source wraps. -/
import Main

namespace Solady
open Tarn hiding dispatch
open Tarn.Tx

/-! ### The calendar -/

/-- Each fourth year, but of the hundreds only each fourth. -/
def IsLeap (y : Nat) : Prop := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

instance (y : Nat) : Decidable (IsLeap y) := inferInstanceAs (Decidable (_ ∧ _))

theorem not_leap {y : Nat} (h : ¬ IsLeap y) : y % 4 ≠ 0 ∨ y % 100 = 0 ∧ y % 400 ≠ 0 := by
  by_cases a : y % 4 = 0
  · by_cases b : y % 100 = 0
    · exact .inr ⟨b,fun c => h ⟨a,.inr c⟩⟩
    · exact absurd ⟨a,.inl b⟩ h
  · exact .inl a

/-- The days of month `m`, from 1 for January. -/
def monthDays (y m : Nat) : Nat :=
  if m = 2 then if IsLeap y then 29 else 28
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A date in the range of the library. -/
structure IsDate (y m d : Nat) : Prop where
  year : 1970 ≤ y ∧ y ≤ 0xffffffff
  month : 1 ≤ m ∧ m ≤ 12
  day : 1 ≤ d ∧ d ≤ monthDays y m

/-- The date after this one. -/
def tomorrow (y m d : Nat) : Nat × Nat × Nat :=
  if d < monthDays y m then (y,m,d+1) else if m < 12 then (y,m+1,1) else (y+1,1,1)

/-! ### The formulas without a wrap -/

/-- The year that starts in March. -/
def marchYear (y m : Nat) : Nat := if m < 3 then y - 1 else y

/-- The days before month `m` in a year that starts in March. -/
def before (m : Nat) : Nat := ((m + 9) % 12 * 62719 + 769) / 2048

/-- The days before year `n` of 400. -/
def yearsDays (n : Nat) : Nat := n * 365 + n / 4 - n / 100

/-- Days since 0000-03-01, which is 719468 days before 1970-01-01. -/
def serial (y m d : Nat) : Nat :=
  marchYear y m / 400 * 146097 + yearsDays (marchYear y m % 400) + before m + (d - 1)

/-- The year of 400 that day `e` of them is in. -/
def yearOf (e : Nat) : Nat := (e + e / 36524 - e / 1460 - if e = 146096 then 1 else 0) / 365

/-- The month from March on that day `n` of a year is in. -/
def marchMonth (n : Nat) : Nat := (n * 5 + 2) / 153

theorem before_table : before 1 = 306 ∧ before 2 = 337 ∧ before 3 = 0 ∧ before 4 = 31 ∧ before 5 = 61 ∧
    before 6 = 92 ∧ before 7 = 122 ∧ before 8 = 153 ∧ before 9 = 184 ∧ before 10 = 214 ∧
    before 11 = 245 ∧ before 12 = 275 := by decide

/-- A case for each month. -/
theorem months {p : Nat → Prop} {m : Nat} (h : 1 ≤ m ∧ m ≤ 12)
    (all : p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12) : p m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := all
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- How long the year is in which day `before m + d - 1` lies. -/
theorem day_lt {y m d : Nat} (h : IsDate y m d) :
    before m + (d - 1) < 365 ∨ before m + (d - 1) = 365 ∧ m = 2 ∧ IsLeap y := by
  obtain ⟨_,hm,hd⟩ := h
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := before_table
  revert hd
  refine months (p := fun m => 1 ≤ d ∧ d ≤ monthDays y m →
    before m + (d - 1) < 365 ∨ before m + (d - 1) = 365 ∧ m = 2 ∧ IsLeap y) hm ?_
  simp only [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
  unfold monthDays
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro hd <;> simp at hd ⊢ <;> (try omega)
  split at hd
  · rename_i l
    by_cases e : d = 29
    · exact .inr ⟨by omega,l⟩
    · exact .inl (by omega)
  · exact .inl (by omega)

/-- A year of 400 is found from any of its days. -/
theorem yearOf_eq {n r : Nat} (hn : n < 400) (hr : r < 365 ∨ r = 365 ∧ (n + 1) % 4 = 0 ∧ ((n + 1) % 100 ≠ 0 ∨ n = 399)) :
    yearOf (yearsDays n + r) = n ∧ yearsDays n + r < 146097 := by
  obtain ⟨c,q,s,hc,hq,hs,rfl⟩ : ∃ c q s, c < 4 ∧ q < 25 ∧ s < 4 ∧ n = 100 * c + 4 * q + s :=
    ⟨n/100,n%100/4,n%4,by omega,by omega,by omega,by omega⟩
  have days : yearsDays (100 * c + 4 * q + s) = 36524 * c + 1461 * q + 365 * s := by
    unfold yearsDays
    omega
  rw [days]
  unfold yearOf
  have edge : r < 365 ∨ s = 3 ∧ (q < 24 ∨ c = 3) := by
    rcases hr with lt | ⟨_,four,most⟩
    · exact .inl lt
    · refine .inr ⟨by omega,?_⟩
      rcases most with m | m <;> omega
  refine ⟨?_,by omega⟩
  by_cases last : 36524 * c + 1461 * q + 365 * s + r = 146096
  · rw [ite_eq_left last]
    omega
  · have hundred : (36524 * c + 1461 * q + 365 * s + r) / 36524 = c := by omega
    rw [ite_eq_right last, hundred]
    by_cases late : 24 * c + q + 365 * s + r < 1460
    · rw [show (36524 * c + 1461 * q + 365 * s + r) / 1460 = 25 * c + q by omega]
      omega
    · rw [show (36524 * c + 1461 * q + 365 * s + r) / 1460 = 25 * c + q + 1 by omega]
      omega

/-! ### There and back -/

def ofSerial (z : Nat) : Nat × Nat × Nat :=
  let e := z % 146097
  let n := yearOf e
  let r := e - yearsDays n
  let mp := marchMonth r
  let m := if mp < 10 then mp + 3 else mp - 9
  (n + z / 146097 * 400 + (if m < 3 then 1 else 0),m,r - (mp * 62719 + 769) / 2048 + 1)

/-- The most days that month `m` has in any year. -/
def monthMost (m : Nat) : Nat := if m = 2 then 29 else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

private theorem month_most {y m d : Nat} (hd : 1 ≤ d ∧ d ≤ monthDays y m) : d ≤ monthMost m := by
  refine Nat.le_trans hd.2 ?_
  unfold monthDays monthMost
  split <;> (try split) <;> omega

/-- The month and the day are found from the day of the year. -/
private theorem month_eq {y m d : Nat} (h : IsDate y m d) :
    marchMonth (before m + (d - 1)) = (m + 9) % 12 := by
  obtain ⟨_,hm,hd⟩ := h
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := before_table
  have most := month_most hd
  have one := hd.1
  clear hd
  revert most
  unfold marchMonth
  refine months (p := fun m => d ≤ monthMost m → ((before m + (d - 1)) * 5 + 2) / 153 = (m + 9) % 12) hm ?_
  simp only [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
  unfold monthMost
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro most <;> simp at most <;> omega

private theorem year_day {y m d : Nat} (h : IsDate y m d) :
    yearOf (yearsDays (marchYear y m % 400) + (before m + (d - 1))) = marchYear y m % 400 ∧
      yearsDays (marchYear y m % 400) + (before m + (d - 1)) < 146097 := by
  refine yearOf_eq (Nat.mod_lt _ (by decide)) ?_
  rcases day_lt h with lt | ⟨eq,rfl,leap⟩
  · exact .inl lt
  · have := h.year
    unfold IsLeap at leap
    rw [show marchYear y 2 = y - 1 from rfl]
    rcases leap with ⟨four,rare | all⟩
    · exact .inr ⟨eq,by omega,.inl (by omega)⟩
    · exact .inr ⟨eq,by omega,.inr (by omega)⟩

theorem ofSerial_serial {y m d : Nat} (h : IsDate y m d) : ofSerial (serial y m d) = (y,m,d) := by
  obtain ⟨year,lt⟩ := year_day h
  have low : serial y m d % 146097 = yearsDays (marchYear y m % 400) + (before m + (d - 1)) := by
    unfold serial; omega
  have high : serial y m d / 146097 = marchYear y m / 400 := by
    unfold serial; omega
  have mon := month_eq h
  obtain ⟨hy,hm,hd⟩ := h
  have back : (if (m + 9) % 12 < 10 then (m + 9) % 12 + 3 else (m + 9) % 12 - 9) = m := by split <;> omega
  unfold ofSerial
  simp only [low, high, year, Nat.add_sub_cancel_left, mon, back]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show marchYear y m % 400 + marchYear y m / 400 * 400 + (if m < 3 then 1 else 0) = y
    unfold marchYear
    split <;> omega
  · show before m + (d - 1) - before m + 1 = d
    omega

/-! ### One day more -/

private theorem years (y : Nat) : y / 400 * 146097 + yearsDays (y % 400) + y / 100 = y * 365 + y / 4 + y / 400 := by
  unfold yearsDays; omega

/-- `years` for two years, where the counts of the later one are greater by
    `i`, `j` and `k`. -/
private theorem year_step {y P Q A B y4 y1 y0 z4 z1 z0 n : Nat} (i j k : Nat) (pos : 1 ≤ y)
    (a : P + A + y1 = y * 365 + y4 + y0) (b : Q + B + z1 = (y - 1) * 365 + z4 + z0)
    (h4 : y4 = z4 + i) (h1 : y1 = z1 + j) (h0 : y0 = z0 + k) (e : i + k + 365 = j + n) : P + A = Q + B + n := by omega

private theorem next_year {y : Nat} (pos : 1 ≤ y) :
    y / 400 * 146097 + yearsDays (y % 400) =
      (y - 1) / 400 * 146097 + yearsDays ((y - 1) % 400) + if IsLeap y then 366 else 365 := by
  by_cases l : IsLeap y
  · rw [ite_eq_left l]
    unfold IsLeap at l
    rcases l with ⟨four,rare | all⟩
    · exact year_step 1 0 0 pos (years y) (years (y - 1)) (by omega) (by omega) (by omega) rfl
    · exact year_step 1 1 1 pos (years y) (years (y - 1)) (by omega) (by omega) (by omega) rfl
  · rw [ite_eq_right l]
    rcases not_leap l with other | ⟨rare,all⟩
    · exact year_step 0 0 0 pos (years y) (years (y - 1)) (by omega) (by omega) (by omega) rfl
    · exact year_step 1 1 0 pos (years y) (years (y - 1)) (by omega) (by omega) (by omega) rfl

/-- The number of a date is one less than that of the next. -/
theorem serial_tomorrow {y m d : Nat} (h : IsDate y m d) :
    serial (tomorrow y m d).1 (tomorrow y m d).2.1 (tomorrow y m d).2.2 = serial y m d + 1 := by
  obtain ⟨hy,hm,hd⟩ := h
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := before_table
  have years := next_year (y := y) (by omega)
  unfold tomorrow
  by_cases c : d < monthDays y m
  · rw [ite_eq_left c]
    show serial y m (d + 1) = _
    have : d + 1 - 1 = d - 1 + 1 := by omega
    unfold serial
    rw [this]
    exact (Nat.add_assoc _ _ _).symm
  · have d_eq : d = monthDays y m := by omega
    rw [ite_eq_right c]
    subst d_eq
    clear c hd
    revert hm
    intro hm
    refine months (p := fun m => serial (if m < 12 then (y,m+1,1) else (y+1,1,1)).1 (if m < 12 then (y,m+1,1) else (y+1,1,1)).2.1
      (if m < 12 then (y,m+1,1) else (y+1,1,1)).2.2 = serial y m (monthDays y m) + 1) hm ?_
    unfold serial marchYear monthDays
    by_cases l : IsLeap y <;> simp only [l, ite_true, ite_false] at years <;>
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,l] <;> omega

theorem monthDays_pos (y m : Nat) : 1 ≤ monthDays y m := by
  unfold monthDays
  repeat' split
  all_goals decide

theorem monthDays_le (y m : Nat) : monthDays y m ≤ 31 := by
  unfold monthDays
  repeat' split
  all_goals decide

/-- The next date is in the range too, but for the last. -/
theorem tomorrow_date {y m d : Nat} (h : IsDate y m d) (more : y ≠ 0xffffffff ∨ m ≠ 12 ∨ d ≠ 31) :
    IsDate (tomorrow y m d).1 (tomorrow y m d).2.1 (tomorrow y m d).2.2 := by
  obtain ⟨hy,hm,hd⟩ := h
  unfold tomorrow
  by_cases c : d < monthDays y m
  · rw [ite_eq_left c]
    exact ⟨hy,hm,Nat.succ_pos d,c⟩
  · rw [ite_eq_right c]
    by_cases last : m < 12
    · rw [ite_eq_left last]
      exact ⟨hy,⟨Nat.succ_pos m,last⟩,Nat.le_refl 1,monthDays_pos ..⟩
    · rw [ite_eq_right last]
      have : m = 12 := by omega
      subst this
      have : monthDays y 12 = 31 := rfl
      exact ⟨⟨by show 1970 ≤ y + 1; omega,by show y + 1 ≤ 0xffffffff; omega⟩,⟨Nat.le_refl 1,(by decide : 1 ≤ 12)⟩,Nat.le_refl 1,monthDays_pos ..⟩

/-- `MAX_SUPPORTED_EPOCH_DAY` of the library. -/
abbrev LAST : Nat := 0x16d3e098039

/-- Each day up to the last one has a date. -/
theorem date_exists : ∀ n, n ≤ LAST → ∃ y m d, IsDate y m d ∧ serial y m d = 719468 + n
  | 0, _ => ⟨1970,1,1,⟨by decide,by decide,by decide⟩,by decide⟩
  | n+1, le => by
    obtain ⟨y,m,d,h,eq⟩ := date_exists n (by omega)
    have more : y ≠ 0xffffffff ∨ m ≠ 12 ∨ d ≠ 31 := by
      by_cases a : y = 0xffffffff
      · by_cases b : m = 12
        · refine .inr (.inr fun c => ?_)
          subst a b c
          have : serial 0xffffffff 12 31 = 719468 + LAST := by decide
          omega
        · exact .inr (.inl b)
      · exact .inl a
    exact ⟨_,_,_,tomorrow_date h more,by rw [serial_tomorrow h, eq]; omega⟩

private theorem hundreds (y : Nat) : y / 400 * 146097 + yearsDays (y % 400) =
    y / 100 * 36524 + y / 100 / 4 + (y % 100 * 365 + y % 100 / 4) := by
  unfold yearsDays; omega

/-- No date of the range has a number out of it. -/
theorem serial_range {y m d : Nat} (h : IsDate y m d) : 719468 ≤ serial y m d ∧ serial y m d ≤ 719468 + LAST := by
  have r := day_lt h
  have total := hundreds (marchYear y m)
  obtain ⟨hy,hm,hd⟩ := h
  unfold serial
  by_cases c : m < 3
  · have e : marchYear y m = y - 1 := ite_eq_left c
    have : 306 ≤ before m ∧ before m + (d - 1) ≤ 365 := by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl
      · exact ⟨by decide,by omega⟩
      · exact ⟨by decide,by omega⟩
    rw [e] at total ⊢
    have : (y - 1) / 100 = 42949672 ∨ (y - 1) / 100 < 42949672 := by omega
    unfold LAST
    constructor <;> omega
  · have e : marchYear y m = y := ite_eq_right c
    have : before m + (d - 1) ≤ 305 := by
      have := month_most hd
      obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := before_table
      revert c this
      refine months (p := fun m => ¬ m < 3 → d ≤ monthMost m → before m + (d - 1) ≤ 305) hm ?_
      simp only [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
      unfold monthMost
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro _ most <;> simp at most <;> omega
    rw [e] at total ⊢
    have : y / 100 = 42949672 ∨ y / 100 < 42949672 := by omega
    unfold LAST
    constructor <;> omega

/-! ### The words of the source -/

private def toDay (y m d : Nat) : Nat :=
  let y := wsub y (wlt m 3)
  let doy := wadd (wshr 11 (wadd (wmul 62719 (wmod (wadd m 9) 12)) 769)) d
  let n := wmod y 400
  let doe := wsub (wadd (wadd (wmul n 365) (wshr 2 n)) doy) (wdiv n 100)
  wsub (wadd (wmul (wdiv y 400) 146097) doe) 719469

private theorem to_eq (y m d : U256) : ∃ r : U256, toEpochDay y m d = pure r ∧ r.val = toDay y.val m.val d.val :=
  ⟨_,rfl,rfl⟩

/-! Each operation where it does not wrap. -/

private theorem add_nat {a b : Nat} (h : a + b < 2^256) : wadd a b = a + b := Nat.mod_eq_of_lt h
private theorem mul_nat {a b : Nat} (h : a * b < 2^256) : wmul a b = a * b := Nat.mod_eq_of_lt h
private theorem sub_nat {a b : Nat} (le : b ≤ a) (h : a < 2^256) : wsub a b = a - b := by unfold wsub; omega
private theorem div_nat {a b : Nat} (h : b ≠ 0) : wdiv a b = a / b := ite_eq_right h
private theorem mod_nat {a b : Nat} (h : b ≠ 0) : wmod a b = a % b := ite_eq_right h
private theorem shr_nat {n a : Nat} (h : n < 256) : wshr n a = a / 2^n := ite_eq_left h

private theorem before_nat {m : Nat} (h : m < 12) : wshr 11 (wadd (wmul m 62719) 769) = (m * 62719 + 769) / 2048 := by
  rw [mul_nat (by omega), add_nat (by omega), shr_nat (by decide)]

private theorem before_le (m : Nat) : before m ≤ 337 := by unfold before; omega

private theorem yearsDays_nat {n : Nat} (h : n < 400) :
    wsub (wadd (wmul 365 n) (wshr 2 n)) (wdiv n 100) = yearsDays n := by
  rw [mul_nat (by omega), shr_nat (by decide), div_nat (by decide), add_nat (by omega), sub_nat (by omega) (by omega)]
  unfold yearsDays
  omega

private theorem toDay_eq {y m d : Nat} (h : IsDate y m d) : toDay y m d = serial y m d - 719468 := by
  have range := serial_range h
  have := day_lt h
  have := before_le m
  obtain ⟨hy,hm,hd⟩ := h
  have small : marchYear y m ≤ 0xffffffff := by unfold marchYear; split <;> omega
  have march : wsub y (wlt m 3) = marchYear y m := by
    unfold wlt marchYear
    split
    · exact sub_nat (by omega) (by omega)
    · exact sub_nat (by omega) (by omega)
  have doy : wadd (wshr 11 (wadd (wmul 62719 (wmod (wadd m 9) 12)) 769)) d = before m + d := by
    rw [add_nat (a := m) (by omega), mod_nat (by decide), show wmul 62719 ((m + 9) % 12) = wmul ((m + 9) % 12) 62719 from
      congrArg (· % 2^256) (Nat.mul_comm ..), before_nat (by omega)]
    exact add_nat (by show before m + d < _; omega)
  unfold toDay
  simp only [march, doy]
  unfold serial at *
  have four : marchYear y m % 400 < 400 := Nat.mod_lt _ (by decide)
  have days : yearsDays (marchYear y m % 400) =
      marchYear y m % 400 * 365 + marchYear y m % 400 / 4 - marchYear y m % 400 / 100 := rfl
  rw [mod_nat (by decide), div_nat (by decide), div_nat (by decide), shr_nat (by decide), mul_nat (b := 365) (by omega),
    mul_nat (by omega), add_nat (a := marchYear y m % 400 * 365) (by omega), add_nat (b := before m + d) (by omega),
    sub_nat (b := marchYear y m % 400 / 100) (by omega) (by omega), add_nat (by omega), sub_nat (by omega) (by omega)]
  omega

private def ofDay (e : Nat) : List Nat :=
  let z := wadd e 719468
  let doe := wmod z 146097
  let n := wdiv (wsub (wsub (wadd doe (wdiv doe 36524)) (wdiv doe 1460)) (weq doe 146096)) 365
  let r := wsub doe (wsub (wadd (wmul 365 n) (wshr 2 n)) (wdiv n 100))
  let mp := wdiv (wadd (wmul 5 r) 2) 153
  let d := wadd (wsub r (wshr 11 (wadd (wmul mp 62719) 769))) 1
  let m := wbyte mp (wshl 160 0x030405060708090a0b0c0102)
  let y := wadd (wadd n (wmul (wdiv z 146097) 400)) (wlt m 3)
  [y,m,d]

private theorem lit (n : Nat) (h : n < 2^256) : (no_index (OfNat.ofNat n) : U256).val = OfNat.ofNat n := Nat.mod_eq_of_lt h

private theorem of_eq (e : U256) : ofEpochDay e = pure (ofDay e.val) := by
  unfold ofEpochDay ofDay
  simp (discharger := decide) only [add, sub, mul, div, mod, shr, shl, lt, eq, byte, lit]

private theorem month_byte : ∀ mp, mp < 12 →
    wbyte mp (wshl 160 0x030405060708090a0b0c0102) = if mp < 10 then mp + 3 else mp - 9 := by decide

private theorem ofDay_eq {y m d : Nat} (h : IsDate y m d) : ofDay (serial y m d - 719468) = [y,m,d] := by
  have range := serial_range h
  obtain ⟨year,lt⟩ := year_day h
  have mon := month_eq h
  have day := day_lt h
  have := before_le m
  have low : serial y m d % 146097 = yearsDays (marchYear y m % 400) + (before m + (d - 1)) := by
    unfold serial; omega
  have high : serial y m d / 146097 = marchYear y m / 400 := by
    unfold serial; omega
  obtain ⟨hy,hm,hd⟩ := h
  have z : wadd (serial y m d - 719468) 719468 = serial y m d := by
    unfold LAST at range
    rw [add_nat (by omega)]
    omega
  have e : wmod (serial y m d) 146097 = yearsDays (marchYear y m % 400) + (before m + (d - 1)) := low
  have n : ∀ e, e < 146097 → wdiv (wsub (wsub (wadd e (wdiv e 36524)) (wdiv e 1460)) (weq e 146096)) 365 = yearOf e := by
    intro e small
    have one : weq e 146096 ≤ 1 ∧ weq e 146096 ≤ e := by unfold weq; split <;> constructor <;> omega
    rw [div_nat (by decide), div_nat (by decide), div_nat (by decide), add_nat (by omega), sub_nat (b := e / 1460) (by omega) (by omega),
      sub_nat (by omega) (by omega)]
    rfl
  have four : marchYear y m % 400 < 400 := Nat.mod_lt _ (by decide)
  have r : wsub (yearsDays (marchYear y m % 400) + (before m + (d - 1)))
      (wsub (wadd (wmul 365 (marchYear y m % 400)) (wshr 2 (marchYear y m % 400))) (wdiv (marchYear y m % 400) 100)) =
      before m + (d - 1) := by
    rw [yearsDays_nat four, sub_nat (by omega) (by omega), Nat.add_sub_cancel_left]
  have mp : wdiv (wadd (wmul 5 (before m + (d - 1))) 2) 153 = (m + 9) % 12 := by
    rw [← mon, mul_nat (by omega), add_nat (by omega), div_nat (by decide), Nat.mul_comm]
    rfl
  have first : wadd (wsub (before m + (d - 1)) (wshr 11 (wadd (wmul ((m + 9) % 12) 62719) 769))) 1 = d := by
    rw [before_nat (by omega), show ((m + 9) % 12 * 62719 + 769) / 2048 = before m from rfl, sub_nat (by omega) (by omega),
      add_nat (by omega)]
    omega
  have years : wadd (wadd (marchYear y m % 400) (wmul (wdiv (serial y m d) 146097) 400)) (wlt m 3) = y := by
    rw [show wdiv (serial y m d) 146097 = marchYear y m / 400 from high]
    have : marchYear y m + wlt m 3 = y := by unfold marchYear wlt; split <;> omega
    rw [mul_nat (by omega), add_nat (a := marchYear y m % 400) (by omega), add_nat (by omega)]
    omega
  have back : (if (m + 9) % 12 < 10 then (m + 9) % 12 + 3 else (m + 9) % 12 - 9) = m := by split <;> omega
  unfold ofDay
  simp only [z, e, n _ lt, year, r, mp, month_byte _ (Nat.mod_lt _ (by decide)), back, first, years]

/-! ### What the functions return -/

/-- The number of a day from its date: 0 for 1970-01-01, and one more for the
    date after. With `date_exists` this fixes each number of the range. -/
theorem dateToEpochDay_exact {y m d : U256} (h : IsDate y.val m.val d.val) :
    ∃ r : U256, dateToEpochDay y m d = pure r ∧ r.val = serial y.val m.val d.val - 719468 := by
  obtain ⟨r,run,eq⟩ := to_eq y m d
  exact ⟨r,run,eq.trans (toDay_eq h)⟩

theorem first_day : serial 1970 1 1 - 719468 = 0 := by decide

theorem next_day {y m d y' m' d' : U256} (h : IsDate y.val m.val d.val) (h' : IsDate y'.val m'.val d'.val)
    (next : (y'.val,m'.val,d'.val) = tomorrow y.val m.val d.val) :
    ∃ r r' : U256, dateToEpochDay y m d = pure r ∧ dateToEpochDay y' m' d' = pure r' ∧ r'.val = r.val + 1 := by
  obtain ⟨a,ra,ea⟩ := dateToEpochDay_exact h
  obtain ⟨b,rb,eb⟩ := dateToEpochDay_exact h'
  have t := serial_tomorrow h
  rw [← next] at t
  have := serial_range h
  have t : serial y'.val m'.val d'.val = serial y.val m.val d.val + 1 := t
  exact ⟨a,b,ra,rb,by omega⟩

/-- A date to its time and back gives the date, at any second of the day. -/
theorem date_round_trip {y m d : U256} (h : IsDate y.val m.val d.val) :
    ∃ t : U256, dateToTimestamp y m d = pure t ∧
      ∀ s : U256, t.val ≤ s.val → s.val < t.val + 86400 → timestampToDate s = pure [y.val,m.val,d.val] := by
  obtain ⟨r,run,eq⟩ := to_eq y m d
  rw [toDay_eq h] at eq
  have range := serial_range h
  have t : wmul r.val 86400 = r.val * 86400 := by
    unfold LAST at range
    exact mul_nat (by omega)
  refine ⟨mul r 86400,?_,fun s low high => ?_⟩
  · unfold dateToTimestamp
    rw [run]
    rfl
  · have low : wmul r.val 86400 ≤ s.val := low
    have high : s.val < wmul r.val 86400 + 86400 := high
    have : (div s 86400).val = serial y.val m.val d.val - 719468 := by
      show s.val / 86400 = _
      omega
    show ofEpochDay (div s 86400) = _
    rw [of_eq, this, ofDay_eq h]

/-- Each supported time has a date, and that gives the start of its day. -/
theorem time_round_trip {t : U256} (small : t.val ≤ 0x1e18549868c76ff) :
    ∃ y m d : U256, IsDate y.val m.val d.val ∧ timestampToDate t = pure [y.val,m.val,d.val] ∧
      ∃ r : U256, dateToTimestamp y m d = pure r ∧ r.val = t.val / 86400 * 86400 := by
  obtain ⟨y,m,d,h,eq⟩ := date_exists (t.val / 86400) (by unfold LAST; omega)
  have hy : y < 2^256 := Nat.lt_of_le_of_lt h.year.2 (by decide)
  have hm : m < 2^256 := Nat.lt_of_le_of_lt h.month.2 (by decide)
  have hd : d < 2^256 := Nat.lt_of_le_of_lt (Nat.le_trans h.day.2 (monthDays_le ..)) (show 31 < 2^256 by decide)
  obtain ⟨r,run,val⟩ := to_eq ⟨y,hy⟩ ⟨m,hm⟩ ⟨d,hd⟩
  have val := val.trans (toDay_eq h)
  refine ⟨⟨y,hy⟩,⟨m,hm⟩,⟨d,hd⟩,h,?_,mul r 86400,?_,?_⟩
  · show ofEpochDay (div t 86400) = _
    rw [of_eq]
    have : (div t 86400).val = serial y m d - 719468 := by
      show t.val / 86400 = _
      omega
    rw [this, ofDay_eq h]
  · unfold dateToTimestamp
    rw [run]
    rfl
  · show wmul r.val 86400 = _
    rw [val, show serial y m d - 719468 = t.val / 86400 by omega]
    exact mul_nat (by omega)

/-- The low 2 or 4 bits. -/
private theorem low_bits (y : Nat) : wand 3 y = y % 4 ∧ wand 15 y = y % 16 := by
  have a : (3 &&& y) % 2^2 = 3 % 2^2 &&& y % 2^2 := Nat.and_mod_two_pow
  have b : (15 &&& y) % 2^4 = 15 % 2^4 &&& y % 2^4 := Nat.and_mod_two_pow
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (by decide))] at a b
  have two : ∀ r, r < 4 → 3 % 2^2 &&& r = r := by decide
  have four : ∀ r, r < 16 → 15 % 2^4 &&& r = r := by decide
  exact ⟨a.trans (two _ (Nat.mod_lt _ (by decide))),b.trans (four _ (Nat.mod_lt _ (by decide)))⟩

theorem leap_exact (y : U256) : (leap y).val = if IsLeap y.val then 1 else 0 := by
  show wiszero (wand (wadd (wmul (wiszero (wmod y.val 25)) 12) 3) y.val) = _
  have ⟨two,four⟩ := low_bits y.val
  by_cases h : y.val % 25 = 0
  · rw [show wiszero (wmod y.val 25) = 1 from ite_eq_left h, show wadd (wmul 1 12) 3 = 15 from rfl, four]
    unfold wiszero
    by_cases l : IsLeap y.val
    · rw [ite_eq_left l]
      unfold IsLeap at l
      exact ite_eq_left (by omega)
    · rw [ite_eq_right l]
      have := not_leap l
      exact ite_eq_right (by omega)
  · rw [show wiszero (wmod y.val 25) = 0 from ite_eq_right h, show wadd (wmul 0 12) 3 = 3 from rfl, two]
    unfold wiszero
    by_cases l : IsLeap y.val
    · rw [ite_eq_left l]
      unfold IsLeap at l
      exact ite_eq_left (by omega)
    · rw [ite_eq_right l]
      have := not_leap l
      exact ite_eq_right (by omega)

/-- For every year that a word holds. -/
theorem isLeapYear_exact (y : U256) : isLeapYear y = pure [if IsLeap y.val then 1 else 0] := by
  unfold isLeapYear
  rw [leap_exact]

private theorem length_byte : ∀ m, m < 32 → wbyte m (wshl 152 0x1f1c1f1e1f1e1f1f1e1f1e1f) =
    if m = 0 ∨ 12 < m then 0 else if m = 2 then 28 else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31 := by decide

/-- The days of the month, and 0 where the word is no month. -/
theorem monthLength_exact (y m : U256) :
    (monthLength y m).val = if 1 ≤ m.val ∧ m.val ≤ 12 then monthDays y.val m.val else 0 := by
  show wadd (wbyte m.val (wshl 152 0x1f1c1f1e1f1e1f1f1e1f1e1f)) (wand (weq m.val 2) (leap y).val) = _
  rw [leap_exact]
  have b : wbyte m.val (wshl 152 0x1f1c1f1e1f1e1f1f1e1f1e1f) =
      if m.val = 0 ∨ 12 < m.val then 0 else if m.val = 2 then 28
      else if m.val = 4 ∨ m.val = 6 ∨ m.val = 9 ∨ m.val = 11 then 30 else 31 := by
    by_cases s : m.val < 32
    · exact length_byte _ s
    · rw [ite_eq_left (by omega)]
      exact ite_eq_right s
  rw [b]
  unfold monthDays weq
  by_cases two : m.val = 2
  · by_cases l : IsLeap y.val <;> simp only [two, l] <;> rfl
  · rw [ite_eq_right two, ite_eq_right two, ite_eq_right two, show ∀ x, wand 0 x = 0 from Nat.zero_and,
      add_nat (by repeat' split
                  all_goals decide), Nat.add_zero]
    by_cases first : 1 ≤ m.val
    · by_cases last : m.val ≤ 12
      · rw [ite_eq_left (show 1 ≤ m.val ∧ m.val ≤ 12 from ⟨first,last⟩), ite_eq_right fun h => h.elim (by omega) (by omega)]
      · rw [ite_eq_left (.inr (by omega)), ite_eq_right fun h => last h.2]
    · rw [ite_eq_left (.inl (by omega)), ite_eq_right fun h => first h.1]

theorem daysInMonth_exact (y m : U256) :
    ∃ r : U256, daysInMonth y m = pure r ∧
      r.val = if 1 ≤ m.val ∧ m.val ≤ 12 then monthDays y.val m.val else 0 := ⟨_,rfl,monthLength_exact y m⟩

private theorem within {a b c n : Nat} (hb : b < 2^256) (pos : 0 < n) (size : a + n = c + 1) (hc : c < 2^256) :
    wlt (wsub b a) n = if a ≤ b ∧ b ≤ c then 1 else 0 := by
  unfold wlt wsub
  by_cases low : a ≤ b
  · by_cases high : b ≤ c
    · rw [ite_eq_left (show a ≤ b ∧ b ≤ c from ⟨low,high⟩)]
      exact ite_eq_left (by omega)
    · rw [ite_eq_right (show ¬ (a ≤ b ∧ b ≤ c) from fun h => high h.2)]
      exact ite_eq_right (by omega)
  · rw [ite_eq_right (show ¬ (a ≤ b ∧ b ≤ c) from fun h => low h.1)]
    exact ite_eq_right (by omega)

/-- Three words are a supported date exactly where they are a date from 1970
    on with a year below 2^32. -/
theorem isSupportedDate_exact (y m d : U256) :
    ∃ r, isSupportedDate y m d = pure [r] ∧ (r = 1 ∧ IsDate y.val m.val d.val ∨ r = 0 ∧ ¬ IsDate y.val m.val d.val) := by
  unfold isSupportedDate
  refine ⟨_,rfl,?_⟩
  simp (discharger := decide) only [and, lt, sub, lit]
  show wand (wlt (wsub y.val 1970) (wsub 0xffffffff 1969)) (wand (wlt (wsub m.val 1) 12) (wlt (wsub d.val 1) (monthLength y m).val)) = 1 ∧ _ ∨
    wand (wlt (wsub y.val 1970) (wsub 0xffffffff 1969)) (wand (wlt (wsub m.val 1) 12) (wlt (wsub d.val 1) (monthLength y m).val)) = 0 ∧ _
  rw [monthLength_exact]
  have hy := y.bound
  have hm := m.bound
  have hd := d.bound
  have most := monthDays_le y.val m.val
  have year : wlt (wsub y.val 1970) (wsub 0xffffffff 1969) = if 1970 ≤ y.val ∧ y.val ≤ 0xffffffff then 1 else 0 :=
    within hy (by decide) rfl (by decide)
  have month : wlt (wsub m.val 1) 12 = if 1 ≤ m.val ∧ m.val ≤ 12 then 1 else 0 :=
    within hm (by decide) rfl (by decide)
  rw [year, month]
  by_cases a : 1970 ≤ y.val ∧ y.val ≤ 0xffffffff
  · by_cases b : 1 ≤ m.val ∧ m.val ≤ 12
    · rw [ite_eq_left a, ite_eq_left b, ite_eq_left b]
      have day : wlt (wsub d.val 1) (monthDays y.val m.val) = if 1 ≤ d.val ∧ d.val ≤ monthDays y.val m.val then 1 else 0 :=
        within hd (monthDays_pos ..) (Nat.add_comm ..) (Nat.lt_of_le_of_lt most (by decide))
      rw [day]
      by_cases c : 1 ≤ d.val ∧ d.val ≤ monthDays y.val m.val
      · exact .inl ⟨by rw [ite_eq_left c]; rfl,⟨a,b,c⟩⟩
      · exact .inr ⟨by rw [ite_eq_right c]; rfl,fun h => c h.day⟩
    · rw [ite_eq_right b]
      exact .inr ⟨by rw [show ∀ x, wand 0 x = 0 from Nat.zero_and]; exact Nat.and_zero _,fun h => b h.month⟩
  · rw [ite_eq_right a]
    exact .inr ⟨Nat.zero_and _,fun h => a h.year⟩

/-- From 1 for Monday to 7 for Sunday: day 0 is a Thursday, and each day has the
    next number. -/
theorem weekday_exact (t : U256) :
    ∃ r : U256, weekday t = pure r ∧ r.val = (t.val / 86400 + 3) % 7 + 1 := by
  refine ⟨_,rfl,?_⟩
  show wadd (wmod (wadd (wdiv t.val 86400) 3) 7) 1 = _
  have := t.bound
  rw [div_nat (by decide), mod_nat (by decide), add_nat (a := t.val / 86400) (by omega), add_nat (by omega)]

/-- info: 'Solady.date_round_trip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms date_round_trip

/-- info: 'Solady.time_round_trip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms time_round_trip

/-- info: 'Solady.next_day' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next_day

/-- info: 'Solady.isLeapYear_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms isLeapYear_exact

/-- info: 'Solady.daysInMonth_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms daysInMonth_exact

/-- info: 'Solady.isSupportedDate_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms isSupportedDate_exact

/-- info: 'Solady.weekday_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms weekday_exact

end Solady
