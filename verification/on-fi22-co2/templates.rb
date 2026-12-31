# Local, independent of the C++ indexing code. Pair directions are increasing.
def test(ok)
 raise "incidence test failed" unless ok
end
def rows(f,n)
 File.readlines(f).map do |line|
  a=line.split.map{|v| Integer(v,10)}
  test(a.length==n)
  a
 end
end
def expect_once(actual,expected)
 test(actual.sort==expected.sort)
 test(actual.uniq.length==actual.length)
end
pairs=(0...8).to_a.combination(2).to_a
covered=[]
rows("tri.rows",6).each do |i,j,k,a,b,c|
 test(i<j&&j<k&&(a+c)%3==b)
 covered.concat([[i,j,a],[i,k,b],[j,k,c]])
end
[0,4].each{|i|(i...i+4).to_a.combination(2){|x|covered << x+[0]}}
expect_once(covered,pairs.flat_map{|e|[0,1,2].map{|t| e+[t]}})
puts "8 points, trits and the two 4-sets OK"
[4,6].each do |n|
 faces=n==4 ? (0...4).to_a.combination(3).to_a : (0...5).flat_map{|i| [[5,i,(i+1)%5],[(i+3)%5,i,(i+1)%5]]}
 found=faces.flat_map{|x|x.sort.combination(2).to_a}
 test(found.sort==((0...n).to_a.combination(2).to_a*2).sort)
end
puts "4 and 6 points with two occurrences per pair OK"
trits=(0..2).to_a
trits.repeated_permutation(6) do |a,b,c,d,e,f|
 trits.repeated_permutation(3) do |p,q,r|
  next unless (a-b+p+c-d+q-e+f-r)%3==0
  trits.product(trits).each do |x,y|
   got=[[],[],[]]
   trits.each do |i|
    j=(a-b+p+i-x)%3
    k=(c-d+q+j-y)%3
    test((e-f+r+i-k)%3==(x+y)%3)
    got[0]<<[(a+i)%3,(b+j)%3]
    got[1]<<[(c+j)%3,(d+k)%3]
    got[2]<<[(e+i)%3,(f+k)%3]
   end
   test(got.all?{|g|g.uniq.size==3})
  end
 end
end
puts "All trit translations and compatible origins OK"
# At a vertex distinct binary partitions of four states yield two independent readings.
[[0,0,1,1],[0,1,0,1],[0,1,1,0]].permutation(2){|a,b|test(a.zip(b).uniq.size==4)}
[0,1].repeated_permutation(3) do |p,q,r|
 conf=[0,1].repeated_permutation(3).map{|x,y,z|[[x,y],[x^p,z],[y^q,z^r]]}
 [0,1,2].combination(2){|i,j|test(conf.map{|v|v.values_at(i,j)}.uniq.size==8)}
end
puts "Four-state binary readings OK"
# Independently check the sign homomorphism on the Fi22 action and trace its words.
signs=[nil]
[1,2].each do |i|
 xs=File.readlines("sources/F22d2.#{i}").drop(1).map{|x|Integer(x)-1}
 test(xs.sort==(0...3510).to_a)
 cycles=0
 seen={}
 xs.each_index do |x|
  next if seen[x]
  j=x
  until seen[j]
   seen[j]=true
   j=xs[j]
  end
  cycles+=1
 end
 signs<<cycles%2
end
test(signs==[nil,0,1])
File.readlines("sources/F22d2G1-max1W1").each do |r|
 op,x,y,z=r.split
 x=Integer(x)
 y=Integer(y)
 if op=="mu"
  signs[Integer(z)]=signs.fetch(x)^signs.fetch(y)
 else
  test(op=="iv")
  signs[y]=signs.fetch(x)
 end
end
test(signs[1,2]==[0,0])
puts "Fi22 index two kernel and generators OK"
