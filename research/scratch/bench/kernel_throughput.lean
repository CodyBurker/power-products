-- kernel throughput probes
def sumTo : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => sumTo n (acc + n)

def phiTab : Nat → Nat := fun r => (List.range r).countP (fun x => Nat.gcd x 210 == 1)

-- Nat.rec style loop of 10^5 steps
theorem t1 : sumTo 100000 0 = 4999950000 := by decide +kernel
-- list fold 10^5
theorem t2 : (List.range 100000).foldl (· + ·) 0 = 4999950000 := by decide +kernel
-- gcd-based count over one big range (2*10^4)
theorem t3 : phiTab 21000 = 4800 := by decide +kernel
