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
[4,6].product([0,1]).each do |v,delta|
 covered=[]
 rows("flags#{v}-#{delta}.txt",12).each do |a|
  incident=Hash.new{|h,k|h[k]=[]}
  edges=a.each_slice(4).to_a
  edges.each do |i,j,u,w|
   test(i<j)
   incident[i]<<u
   incident[j]<<w
   covered << [i,j,u,w]
  end
  test(incident.size==3&&incident.values.all?{|bits|bits.size==2&&(bits[0]^bits[1])==delta})
 end
 expect_once(covered,(0...v).to_a.combination(2).flat_map{|e| [0,1].product([0,1]).map{|a|e+a}})
 puts "Held flags v=#{v}, difference=#{delta} OK"
end
# Recover all three free readings from either pair of endpoint records.
[2,3].each do |p|
 field=(0...p).to_a
 triples=field.repeated_permutation(3).to_a
 triples.each do |s,t,u|
  configs=triples.map{|a,b,c|[[a,b],[(s-a)%p,c],[(t-b)%p,(u-c)%p]]}
  [0,1,2].combination(2){|i,j|test(configs.map{|x|x.values_at(i,j)}.uniq.length==p**3)}
 end
 puts "Endpoint readings p=#{p}, every choice of sums OK"
end
# Balanced object differences on the exceptional 8-point rows.
[15,21].each do |m|
 r=m/3
 (0...3).to_a.repeated_permutation(2) do |a,b|
  block=[]
  (0...3).each do |z|
   (0...r).to_a.repeated_permutation(2) do |i,j|
    block<<[((z+a+b)%3)*r+i,((z+b)%3)*r+j,z*r+(i+j)%r]
   end
  end
  [[0,1,a],[1,2,b],[0,2,(a+b)%3]].each do |i,j,t|
   expect_once(block.map{|x|x.values_at(i,j)},(0...m).to_a.repeated_permutation(2).select{|x,y|(x/r-y/r)%3==t})
  end
 end
 puts "Balanced trits on #{m} objects OK"
end
